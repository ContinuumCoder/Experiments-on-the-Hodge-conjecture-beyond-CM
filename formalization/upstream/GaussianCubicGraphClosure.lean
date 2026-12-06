import MumfordUpstream.CubicAlgebraicProper
import MumfordUpstream.GaussianOriginalCompactFibre
import MumfordUpstream.GaussianWeierstrassGraphComparison
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.OpenImmersion
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

/-! The scheme image of the fixed Gaussian comparison graph in the
product of its two proper models. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicBaseProjection CubicAlgebraicDivisorGlobal
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.GaussianCubicInfinityChart
open MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles (subspaceInclusion)
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option maxHeartbeats 650000

variable (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0)
    (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0)
    (r : RootParameterCharacter)

private abbrev U := originalGaussianFibre p r
private abbrev X := originalGaussianProjectiveFibre p r
private abbrev Y := cubicDivisorScheme (cubicCoefficientsAt p (rootCubicParameter r))
private abbrev a := originalGaussianProjectiveFibre_structure p r
private abbrev b : Y p r ⟶ Spec (.of ℂ) :=
  cubicDivisorProjection _ ≫ OAI.PiExponent.ProjectiveLine.structureMap ℂ
private abbrev u : U p r ⟶ Spec (.of ℂ) := pullback.snd _ _
private abbrev i := originalGaussianFibreProjectiveOpen p r

private def j : U p r ⟶ Y p r :=
  (originalGaussianFibreCompactIso p hp h₀ h₁ hdet r).hom ≫
    markedCompactChartInclusion p (rootCubicParameter r)

private theorem j_over : j p hp h₀ h₁ hdet r ≫ b p r = u p r :=
  originalGaussianFibreCompactIso_over p hp h₀ h₁ hdet r

private instance j_open : IsOpenImmersion (j p hp h₀ h₁ hdet r) := by
  unfold j
  infer_instance

private abbrev product := pullback (a p r) (b p r)

private def graphOverOpen : U p r ⟶ pullback (u p r) (b p r) :=
  pullback.lift (𝟙 _) (j p hp h₀ h₁ hdet r)
    ((Category.id_comp (u p r)).trans (j_over p hp h₀ h₁ hdet r).symm)

private def graphOpen : pullback (u p r) (b p r) ⟶ product p r :=
  pullback.map _ _ _ _ (i p r) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (originalGaussianFibreProjectiveOpen_structure p r).symm) (by simp)

set_option backward.isDefEq.respectTransparency false in
private instance graphOverOpen_closed : IsClosedImmersion (graphOverOpen p hp h₀ h₁ hdet r) := by
  let : IsProper (b p r) := cubicDivisor_proper _
  let e := pullback.congrHom (j_over p hp h₀ h₁ hdet r) (rfl : b p r = b p r)
  let f : U p r ⟶ pullback (j p hp h₀ h₁ hdet r ≫ b p r) (b p r) :=
    pullback.lift (𝟙 (U p r)) (j p hp h₀ h₁ hdet r) (Category.id_comp (j p hp h₀ h₁ hdet r ≫ b p r))
  have h : graphOverOpen p hp h₀ h₁ hdet r = f ≫ e.hom := by
    apply pullback.hom_ext <;>
      simp [graphOverOpen, f, e, pullback.map, Category.assoc]
  let : IsClosedImmersion f := inferInstanceAs
    (IsClosedImmersion (pullback.lift (𝟙 _) (j p hp h₀ h₁ hdet r) (Category.id_comp _)))
  rw [h]
  infer_instance

private instance graphOpen_open : IsOpenImmersion (graphOpen p r) := by
  unfold graphOpen
  exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (originalGaussianFibreProjectiveOpen_open p r) (inferInstance : IsOpenImmersion (𝟙 (Y p r)))
    (originalGaussianFibreProjectiveOpen_structure p r).symm (Category.id_comp (b p r)).symm

private def graph : U p r ⟶ product p r := graphOverOpen p hp h₀ h₁ hdet r ≫ graphOpen p r

private instance graph_immersion : IsImmersion (graph p hp h₀ h₁ hdet r) := by
  unfold graph
  infer_instance

private instance graph_quasiCompact : QuasiCompact (graph p hp h₀ h₁ hdet r) := by
  have : IsProper (b p r) := cubicDivisor_proper _
  have : IsProper ((pullback.fst (a p r) (b p r)) ≫ a p r) := inferInstance
  let : (product p r).IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from (pullback.fst (a p r) (b p r) ≫ a p r)]
    infer_instance
  have : IsAffine (U p r) := by unfold U originalGaussianFibre; infer_instance
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem graph_fst :
    graph p hp h₀ h₁ hdet r ≫ pullback.fst (a p r) (b p r) = i p r := by
  unfold graph graphOverOpen graphOpen pullback.map
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem graph_snd :
    graph p hp h₀ h₁ hdet r ≫ pullback.snd (a p r) (b p r) = j p hp h₀ h₁ hdet r := by
  unfold graph graphOverOpen graphOpen pullback.map
  rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd]

/-- The closure of the comparison graph of the two fixed-parameter models. -/
abbrev gaussianCubicComparison := (graph p hp h₀ h₁ hdet r).ker.subscheme

def gaussianCubicComparisonToWeierstrass :
    gaussianCubicComparison p hp h₀ h₁ hdet r ⟶ X p r :=
  (graph p hp h₀ h₁ hdet r).imageι ≫ pullback.fst _ _

def gaussianCubicComparisonToCubic :
    gaussianCubicComparison p hp h₀ h₁ hdet r ⟶ Y p r :=
  (graph p hp h₀ h₁ hdet r).imageι ≫ pullback.snd _ _

instance gaussianCubicComparisonToWeierstrass_proper :
    IsProper (gaussianCubicComparisonToWeierstrass p hp h₀ h₁ hdet r) := by
  have : IsProper (b p r) := cubicDivisor_proper _
  unfold gaussianCubicComparisonToWeierstrass
  infer_instance

instance gaussianCubicComparisonToCubic_proper :
    IsProper (gaussianCubicComparisonToCubic p hp h₀ h₁ hdet r) := by
  unfold gaussianCubicComparisonToCubic
  infer_instance

abbrev gaussianCubicComparisonOpen : U p r ⟶ gaussianCubicComparison p hp h₀ h₁ hdet r :=
  (graph p hp h₀ h₁ hdet r).toImage

/-- The closed comparison graph restricts to the original isomorphism
on the branch-free chart. -/
theorem gaussianCubicComparisonOpen_isPullback :
    IsPullback (𝟙 (U p r)) (gaussianCubicComparisonOpen p hp h₀ h₁ hdet r)
      (i p r) (gaussianCubicComparisonToWeierstrass p hp h₀ h₁ hdet r) := by
  have h := schemeImage_range_in_open (graph p hp h₀ h₁ hdet r) (graphOverOpen p hp h₀ h₁ hdet r)
    (graphOpen p r) rfl
  have hR : Set.range (graphOpen p r) = pullback.fst (a p r) (b p r) ⁻¹' Set.range (i p r) := by
    unfold graphOpen
    rw [Scheme.Pullback.range_map]
    simp
  rw [hR] at h
  apply IsOpenImmersion.isPullback
  · unfold gaussianCubicComparisonToWeierstrass
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, graph_fst, Category.id_comp]
  · exact TopologicalSpace.Opens.ext h.symm

theorem gaussianCubicComparisonOpen_toCubic :
    gaussianCubicComparisonOpen p hp h₀ h₁ hdet r ≫ gaussianCubicComparisonToCubic p hp h₀ h₁ hdet r =
      j p hp h₀ h₁ hdet r := by
  unfold gaussianCubicComparisonToCubic
  rw [← Category.assoc, Scheme.Hom.toImage_imageι, graph_snd]

private abbrev M := markedCompactAffineChart p (rootCubicParameter r)
private abbrev m : M p r ⟶ Y p r := markedCompactChartInclusion p (rootCubicParameter r)
private abbrev μ : M p r ⟶ Spec (.of ℂ) :=
  pullback.snd _ _ ≫ fixedCubicAffineStructure p (rootCubicParameter r)
private abbrev e : U p r ≅ M p r := originalGaussianFibreCompactIso p hp h₀ h₁ hdet r

private theorem markedCubic_structure : m p r ≫ b p r = μ p r := by
  unfold m markedCompactChartInclusion
  rw [Category.assoc, CubicCompactAffineChart.compactCubicAffineOpen_over]
  rfl

private def graphInMarkedCubic : U p r ⟶ pullback (a p r) (μ p r) :=
  pullback.lift (i p r) (e p hp h₀ h₁ hdet r).hom
    ((originalGaussianFibreProjectiveOpen_structure p r).trans
      (originalGaussianFibreCompactIso_structure p hp h₀ h₁ hdet r).symm)

private def markedCubicProductOpen : pullback (a p r) (μ p r) ⟶ product p r :=
  pullback.map _ _ _ _ (𝟙 _) (m p r) (𝟙 _)
    (by simp) ((Category.comp_id _).trans (markedCubic_structure p r).symm)

private instance markedCubicProductOpen_open : IsOpenImmersion (markedCubicProductOpen p r) := by
  unfold markedCubicProductOpen
  exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (inferInstance : IsOpenImmersion (𝟙 (X p r))) (markedCompactChartInclusion_open p (rootCubicParameter r))
    (Category.id_comp (a p r)).symm (markedCubic_structure p r).symm

set_option backward.isDefEq.respectTransparency false in
private theorem graphInMarkedCubic_factor :
    graphInMarkedCubic p hp h₀ h₁ hdet r ≫ markedCubicProductOpen p r = graph p hp h₀ h₁ hdet r := by
  apply pullback.hom_ext
  · rw [graph_fst]
    unfold graphInMarkedCubic markedCubicProductOpen pullback.map
    rw [Category.assoc, pullback.lift_fst, Category.comp_id, pullback.lift_fst]
  · rw [graph_snd]
    unfold graphInMarkedCubic markedCubicProductOpen pullback.map
    rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
    rfl

private instance graphInMarkedCubic_closed : IsClosedImmersion (graphInMarkedCubic p hp h₀ h₁ hdet r) := by
  let f := graphInMarkedCubic p hp h₀ h₁ hdet r
  let g := pullback.snd (a p r) (μ p r)
  have h : f ≫ g = (e p hp h₀ h₁ hdet r).hom := pullback.lift_snd _ _ _
  have hP : IsProper (f ≫ g) := h.symm ▸ inferInstanceAs (IsProper (e p hp h₀ h₁ hdet r).hom)
  have : IsProper g := inferInstanceAs (IsProper (pullback.snd (a p r) (μ p r)))
  have : IsProper f := IsProper.of_comp f g
  have : IsImmersion (f ≫ markedCubicProductOpen p r) :=
    (graphInMarkedCubic_factor p hp h₀ h₁ hdet r).symm ▸ inferInstanceAs
      (IsImmersion (graph p hp h₀ h₁ hdet r))
  have : IsImmersion f := IsImmersion.of_comp f (markedCubicProductOpen p r)
  apply IsClosedImmersion.of_isPreimmersion
  rw [← Set.image_univ]
  exact f.isClosedMap _ isClosed_univ

/-- The graph closure has no added points above the corresponding marked
open of the compact cubic. -/
theorem gaussianCubicComparisonOpen_toCubic_isPullback :
    IsPullback (e p hp h₀ h₁ hdet r).hom (gaussianCubicComparisonOpen p hp h₀ h₁ hdet r)
      (m p r) (gaussianCubicComparisonToCubic p hp h₀ h₁ hdet r) := by
  have h := schemeImage_range_in_open (graph p hp h₀ h₁ hdet r) (graphInMarkedCubic p hp h₀ h₁ hdet r)
    (markedCubicProductOpen p r) (graphInMarkedCubic_factor p hp h₀ h₁ hdet r).symm
  have hR : Set.range (markedCubicProductOpen p r) = pullback.snd (a p r) (b p r) ⁻¹' Set.range (m p r) := by
    unfold markedCubicProductOpen
    rw [Scheme.Pullback.range_map]
    simp
  rw [hR] at h
  apply IsOpenImmersion.isPullback
  · exact gaussianCubicComparisonOpen_toCubic p hp h₀ h₁ hdet r
  · exact TopologicalSpace.Opens.ext h.symm

private theorem openPullbackRange {W X Y Z : Scheme} {f : W ⟶ X} {i₁ : W ⟶ Y}
    {i₂ : X ⟶ Z} {g : Y ⟶ Z} [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (h : IsPullback f i₁ i₂ g) : g ⁻¹ᵁ i₂.opensRange = i₁.opensRange := by
  rw [← Scheme.Hom.opensRange_pullbackSnd]
  apply TopologicalSpace.Opens.ext
  change Set.range (pullback.snd i₂ g) = Set.range i₁
  rw [← h.isoPullback_inv_snd]
  exact congrArg (fun V : Y.Opens => (V : Set Y))
    (Scheme.Hom.opensRange_comp_of_isIso h.isoPullback.inv i₁)

/-- The two proper comparisons pull back the marked open to the same
open of the graph closure. -/
theorem gaussianCubicComparison_markedPreimages :
    (gaussianCubicComparisonToWeierstrass p hp h₀ h₁ hdet r) ⁻¹ᵁ (i p r).opensRange =
      (gaussianCubicComparisonToCubic p hp h₀ h₁ hdet r) ⁻¹ᵁ (m p r).opensRange :=
  (openPullbackRange (gaussianCubicComparisonOpen_isPullback p hp h₀ h₁ hdet r)).trans
    (openPullbackRange (gaussianCubicComparisonOpen_toCubic_isPullback p hp h₀ h₁ hdet r)).symm

/-- The boundary of the branch-free chart pulls back to the same closed
set from the original model and from the compact cubic. -/
theorem gaussianCubicComparison_boundaryPreimages :
    (gaussianCubicComparisonToWeierstrass p hp h₀ h₁ hdet r) ⁻¹'
      (Set.range (i p r))ᶜ =
    (gaussianCubicComparisonToCubic p hp h₀ h₁ hdet r) ⁻¹'
      (Set.range (m p r))ᶜ :=
  congrArg (fun V : (gaussianCubicComparison p hp h₀ h₁ hdet r).Opens =>
    (V : Set (gaussianCubicComparison p hp h₀ h₁ hdet r))ᶜ)
    (gaussianCubicComparison_markedPreimages p hp h₀ h₁ hdet r)

private abbrev WOver := Over.mk (a p r)
private abbrev COver := Over.mk (b p r)
private abbrev GOver := Over.mk (gaussianCubicComparisonToWeierstrass p hp h₀ h₁ hdet r ≫ a p r)

private def toWOver : GOver p hp h₀ h₁ hdet r ⟶ WOver p r :=
  Over.homMk (gaussianCubicComparisonToWeierstrass p hp h₀ h₁ hdet r) rfl

private def toCOver : GOver p hp h₀ h₁ hdet r ⟶ COver p r :=
  Over.homMk (gaussianCubicComparisonToCubic p hp h₀ h₁ hdet r) (by
    change ((graph p hp h₀ h₁ hdet r).imageι ≫ pullback.snd (a p r) (b p r)) ≫ b p r =
      ((graph p hp h₀ h₁ hdet r).imageι ≫ pullback.fst (a p r) (b p r)) ≫ a p r
    rw [Category.assoc, Category.assoc, pullback.condition])

private abbrev WTop := schemeComplexPointsFunctor.obj (WOver p r)
private abbrev CTop := schemeComplexPointsFunctor.obj (COver p r)
private abbrev GTop := schemeComplexPointsFunctor.obj (GOver p hp h₀ h₁ hdet r)

private def weierstrassBoundary : Set (WTop p r) :=
  schemeComplexPoints.underlying ⁻¹' (Set.range (i p r))ᶜ

private def cubicBoundary : Set (CTop p r) :=
  schemeComplexPoints.underlying ⁻¹' (Set.range (m p r))ᶜ

private abbrev wTop := schemeComplexPointsFunctor.map (toWOver p hp h₀ h₁ hdet r)
private abbrev cTop := schemeComplexPointsFunctor.map (toCOver p hp h₀ h₁ hdet r)

private theorem analyticBoundaryPreimages :
    (wTop p hp h₀ h₁ hdet r) ⁻¹' weierstrassBoundary p r =
      (cTop p hp h₀ h₁ hdet r) ⁻¹' cubicBoundary p r := by
  ext x
  change (gaussianCubicComparisonToWeierstrass p hp h₀ h₁ hdet r (schemeComplexPoints.underlying x)
      ∈ (Set.range (i p r))ᶜ) ↔
    (gaussianCubicComparisonToCubic p hp h₀ h₁ hdet r (schemeComplexPoints.underlying x)
      ∈ (Set.range (m p r))ᶜ)
  exact Set.ext_iff.mp (gaussianCubicComparison_boundaryPreimages p hp h₀ h₁ hdet r)
    (schemeComplexPoints.underlying x)

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev graphBoundary := (wTop p hp h₀ h₁ hdet r) ⁻¹' weierstrassBoundary p r

private theorem weierstrassPreservesComplement :
    Set.MapsTo (wTop p hp h₀ h₁ hdet r) (graphBoundary p hp h₀ h₁ hdet r)ᶜ (weierstrassBoundary p r)ᶜ :=
  fun _ hz => hz

private theorem cubicPreservesComplement :
    Set.MapsTo (cTop p hp h₀ h₁ hdet r) (graphBoundary p hp h₀ h₁ hdet r)ᶜ (cubicBoundary p r)ᶜ := by
  unfold graphBoundary
  rw [analyticBoundaryPreimages]
  exact fun _ hz => hz

/-- The common supported rational Betti group on the fixed comparison
graph. The support is the inverse image of either boundary. -/
abbrev gaussianCubicGraphBoundaryCohomology (n : ℕ) :=
  relativeSingularCohomology Q (GTop p hp h₀ h₁ hdet r) (graphBoundary p hp h₀ h₁ hdet r)ᶜ n

/-- The proper comparison pulls back boundary-supported rational
classes from the original fixed Weierstrass model. -/
def gaussianCubicBoundaryPullbackWeierstrass (n : ℕ) :
    relativeSingularCohomology Q (WTop p r) (weierstrassBoundary p r)ᶜ n ⟶
      gaussianCubicGraphBoundaryCohomology p hp h₀ h₁ hdet r n :=
  relativeSingularCohomologyMap Q (wTop p hp h₀ h₁ hdet r) (weierstrassPreservesComplement p hp h₀ h₁ hdet r) n

/-- The pullback from the compact cubic lands in the same supported
rational group on the graph closure. -/
def gaussianCubicBoundaryPullbackCubic (n : ℕ) :
    relativeSingularCohomology Q (CTop p r) (cubicBoundary p r)ᶜ n ⟶
      gaussianCubicGraphBoundaryCohomology p hp h₀ h₁ hdet r n :=
  relativeSingularCohomologyMap Q (cTop p hp h₀ h₁ hdet r) (cubicPreservesComplement p hp h₀ h₁ hdet r) n

theorem gaussianCubicBoundaryPullbackCubic_forget (n : ℕ) :
    gaussianCubicBoundaryPullbackCubic p hp h₀ h₁ hdet r n ≫
      relativeCohomologyInclusion Q (GTop p hp h₀ h₁ hdet r) (graphBoundary p hp h₀ h₁ hdet r)ᶜ n =
    relativeCohomologyInclusion Q (CTop p r) (cubicBoundary p r)ᶜ n ≫
      Functor.singularCohomologyPullback Q (cTop p hp h₀ h₁ hdet r) n := by
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (relativeCochainInclusion_naturality Q (cTop p hp h₀ h₁ hdet r)
      (cubicPreservesComplement p hp h₀ h₁ hdet r))
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact h

theorem gaussianCubicBoundaryPullbackWeierstrass_forget (n : ℕ) :
    gaussianCubicBoundaryPullbackWeierstrass p hp h₀ h₁ hdet r n ≫
      relativeCohomologyInclusion Q (GTop p hp h₀ h₁ hdet r) (graphBoundary p hp h₀ h₁ hdet r)ᶜ n =
    relativeCohomologyInclusion Q (WTop p r) (weierstrassBoundary p r)ᶜ n ≫
      Functor.singularCohomologyPullback Q (wTop p hp h₀ h₁ hdet r) n := by
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (relativeCochainInclusion_naturality Q (wTop p hp h₀ h₁ hdet r)
      (weierstrassPreservesComplement p hp h₀ h₁ hdet r))
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact h

/-- When classes on the two fixed models agree after restricting their
pullbacks to the common marked open, the graph comparison difference
admits a lift supported on the common boundary. -/
theorem gaussianCubicGraphDifference_boundaryLift (n : ℕ)
    (α : Basic.singularCohomology Q (WTop p r) n)
    (β : Basic.singularCohomology Q (CTop p r) n)
    (h : subspaceCohomologyRestriction Q (GTop p hp h₀ h₁ hdet r) (graphBoundary p hp h₀ h₁ hdet r)ᶜ n
          (Functor.singularCohomologyPullback Q (wTop p hp h₀ h₁ hdet r) n α) =
        subspaceCohomologyRestriction Q (GTop p hp h₀ h₁ hdet r) (graphBoundary p hp h₀ h₁ hdet r)ᶜ n
          (Functor.singularCohomologyPullback Q (cTop p hp h₀ h₁ hdet r) n β)) :
    ∃ γ : gaussianCubicGraphBoundaryCohomology p hp h₀ h₁ hdet r n,
      relativeCohomologyInclusion Q (GTop p hp h₀ h₁ hdet r) (graphBoundary p hp h₀ h₁ hdet r)ᶜ n γ =
        Functor.singularCohomologyPullback Q (wTop p hp h₀ h₁ hdet r) n α -
        Functor.singularCohomologyPullback Q (cTop p hp h₀ h₁ hdet r) n β := by
  change _ ∈ LinearMap.range (relativeCohomologyInclusion Q (GTop p hp h₀ h₁ hdet r)
    (graphBoundary p hp h₀ h₁ hdet r)ᶜ n).hom
  rw [relativeCohomology_range_inclusion, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact h

private abbrev UOver := Over.mk (u p r)

private def markedOver : UOver p r ⟶ GOver p hp h₀ h₁ hdet r :=
  Over.homMk (gaussianCubicComparisonOpen p hp h₀ h₁ hdet r) (by
    change (graph p hp h₀ h₁ hdet r).toImage ≫ (graph p hp h₀ h₁ hdet r).imageι ≫
      pullback.fst (a p r) (b p r) ≫ a p r = _
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, ← Category.assoc, graph_fst]
    exact originalGaussianFibreProjectiveOpen_structure p r)

private instance markedOver_open : IsOpenImmersion (markedOver p hp h₀ h₁ hdet r).left := by
  change IsOpenImmersion (graph p hp h₀ h₁ hdet r).toImage
  infer_instance

/-- The analytic map of the original marked chart into the comparison graph. -/
def gaussianCubicMarkedTop :=
  schemeComplexPointsFunctor.map (markedOver p hp h₀ h₁ hdet r)

private theorem markedOver_analyticRange :
    schemeComplexPoints.underlying ⁻¹' Set.range (markedOver p hp h₀ h₁ hdet r).left =
      (graphBoundary p hp h₀ h₁ hdet r)ᶜ := by
  have hR := openPullbackRange (gaussianCubicComparisonOpen_isPullback p hp h₀ h₁ hdet r)
  ext x
  change schemeComplexPoints.underlying x ∈ (gaussianCubicComparisonOpen p hp h₀ h₁ hdet r).opensRange ↔
    ¬ (gaussianCubicComparisonToWeierstrass p hp h₀ h₁ hdet r (schemeComplexPoints.underlying x)
      ∉ (i p r).opensRange)
  rw [← hR, not_not]
  rfl

private def markedAnalyticIso :
    schemeComplexPointsFunctor.obj (UOver p r) ≅
      TopCat.of ((graphBoundary p hp h₀ h₁ hdet r)ᶜ : Set (GTop p hp h₀ h₁ hdet r)) :=
  TopCat.isoOfHomeo
    ((schemeComplexPoints.openImmersionPointHomeomorph (markedOver p hp h₀ h₁ hdet r)).trans
      (Homeomorph.setCongr (markedOver_analyticRange p hp h₀ h₁ hdet r)))

/-- It suffices to compare the two restrictions on the actual
branch-free chart to obtain the supported difference. -/
theorem gaussianCubicGraphDifference_boundaryLift_of_marked (n : ℕ)
    (α : Basic.singularCohomology Q (WTop p r) n)
    (β : Basic.singularCohomology Q (CTop p r) n)
    (h : Functor.singularCohomologyPullback Q
        (gaussianCubicMarkedTop p hp h₀ h₁ hdet r ≫ wTop p hp h₀ h₁ hdet r) n α =
      Functor.singularCohomologyPullback Q
        (gaussianCubicMarkedTop p hp h₀ h₁ hdet r ≫ cTop p hp h₀ h₁ hdet r) n β) :
    ∃ γ : gaussianCubicGraphBoundaryCohomology p hp h₀ h₁ hdet r n,
      relativeCohomologyInclusion Q (GTop p hp h₀ h₁ hdet r) (graphBoundary p hp h₀ h₁ hdet r)ᶜ n γ =
        Functor.singularCohomologyPullback Q (wTop p hp h₀ h₁ hdet r) n α -
        Functor.singularCohomologyPullback Q (cTop p hp h₀ h₁ hdet r) n β := by
  let E := markedAnalyticIso p hp h₀ h₁ hdet r
  let k := subspaceInclusion (GTop p hp h₀ h₁ hdet r) (graphBoundary p hp h₀ h₁ hdet r)ᶜ
  have hE : E.hom ≫ k = gaussianCubicMarkedTop p hp h₀ h₁ hdet r := by
    ext x
    rfl
  have hI : IsIso (Functor.singularCohomologyPullback Q E.hom n) :=
    inferInstanceAs (IsIso ((Functor.singularCohomologyFunctor Q n).map E.hom.op))
  have he : Function.Injective (Functor.singularCohomologyPullback Q E.hom n) :=
    (ModuleCat.mono_iff_injective _).mp (by infer_instance)
  apply gaussianCubicGraphDifference_boundaryLift p hp h₀ h₁ hdet r n α β
  apply he
  change ((Functor.singularCohomologyPullback Q (wTop p hp h₀ h₁ hdet r) n ≫
        Functor.singularCohomologyPullback Q k n ≫ Functor.singularCohomologyPullback Q E.hom n) α) =
    ((Functor.singularCohomologyPullback Q (cTop p hp h₀ h₁ hdet r) n ≫
        Functor.singularCohomologyPullback Q k n ≫ Functor.singularCohomologyPullback Q E.hom n) β)
  simpa only [← Functor.singularCohomologyPullback_comp, hE] using h

#print axioms gaussianCubicComparisonToWeierstrass_proper
#print axioms gaussianCubicComparisonToCubic_proper
#print axioms gaussianCubicComparisonOpen_isPullback
#print axioms gaussianCubicComparisonOpen_toCubic_isPullback
#print axioms gaussianCubicComparison_boundaryPreimages
#print axioms gaussianCubicBoundaryPullbackWeierstrass_forget
#print axioms gaussianCubicBoundaryPullbackCubic_forget
#print axioms gaussianCubicGraphDifference_boundaryLift
#print axioms gaussianCubicGraphDifference_boundaryLift_of_marked

end

end MumfordUpstream.GaussianCompactCubicChart
