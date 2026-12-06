import MumfordUpstream.CompactHodgeRestrictionImage
import MumfordUpstream.ProjectiveBettiPure
import MumfordUpstream.ProjectiveIntersectionHodgeRestriction
import MumfordUpstream.FourfoldBoundaryHodgeKernel

/-! The bottom pure Hodge structure attached to a projective
compactification, when the restriction kernel is a Hodge substructure. -/

namespace MumfordUpstream.CompactWeightFourQuotient

open AlgebraicGeometry CategoryTheory Limits
open MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open Mumford.Betti
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive fourfold_openRestriction_stableHodgeKernel)
open MumfordUpstream.PureHodgeTransport MumfordUpstream.ProjectiveBettiPure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev res {X Y : CS} (f : X ⟶ Y) (n : ℕ) :=
  (Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map f) n).hom

private theorem res_comp {X Y Z : CS} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    res (f ≫ g) n = (res f n).comp (res g n) := by
  simp only [res, Functor.map_comp, Functor.singularCohomologyPullback_comp, ModuleCat.hom_comp]

variable {U : CS} (W : Variety) (j : U ⟶ W.toOver)

abbrev compactPureFour := projectiveBettiPure W 4 (by decide)

abbrev RestrictionKernelStable : Prop := ∀ i x,
  ((res j 4).rangeRestrict.baseChange ℂ) x = 0 →
    ((res j 4).rangeRestrict.baseChange ℂ) (pureProjector (compactPureFour W) i x) = 0

private theorem rangeRestrict_surjective {V V' : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup V'] [Module ℚ V'] (f : V →ₗ[ℚ] V') : Function.Surjective f.rangeRestrict := by
  rintro ⟨y,x,hy⟩
  exact ⟨x,Subtype.ext hy⟩

/-- The pure Hodge structure on the actual image of rational Betti
restriction from a projective compactification. -/
def fromCompactification (h : RestrictionKernelStable W j) : WeightFourReadout U where
  weight := (res j 4).range
  pureStructure := pureOfSurjectiveWithStableKernel (compactPureFour W) (res j 4).rangeRestrict
    (rangeRestrict_surjective (res j 4)) h

/-- Polarized strictness identifies the diagonal subspace of the quotient
with restrictions of actual rational Hodge classes of the compact model. -/
theorem fromCompactification_hodgeClasses (h : RestrictionKernelStable W j)
    [FiniteDimensional ℚ (W.rationalCohomology 4)] (P : PurePolarization (compactPureFour W)) :
    (fromCompactification W j h).hodgeClasses = compactHodgeRestrictionImage W j 2 := by
  let f : W.rationalCohomology 4 →ₗ[ℚ] (res j 4).range := (res j 4).rangeRestrict
  have hf : Function.Surjective f := rangeRestrict_surjective (res j 4)
  have eq := (map_hodgeClasses_eq_pureQuotient (p := 2) (compactPureFour W) P f hf h).symm
  change (fromCompactification W j h).pureStructure.hodgeClasses 2 =
    ((compactPureFour W).hodgeClasses 2).map f at eq
  change ((fromCompactification W j h).pureStructure.hodgeClasses 2).map (res j 4).range.subtype = _
  rw [eq, ← Submodule.map_comp, projectiveBettiPure_hodgeClasses_two]
  rfl

/-- A class in this pure quotient lifts to every other smooth projective
compactification of the same smooth affine open. -/
theorem fromCompactification_compactLift (h : RestrictionKernelStable W j)
    [FiniteDimensional ℚ (W.rationalCohomology 4)] (P : PurePolarization (compactPureFour W))
    [IsOpenImmersion j.left] (W' : Variety) (j' : U ⟶ W'.toOver) [IsOpenImmersion j'.left]
    (hI : IsIntegral U.left) (hA : IsAffine U.left) (hS : Smooth U.hom)
    (hd : 2 ≤ W.complexDimension) :
    (fromCompactification W j h).hodgeClasses ≤ compactHodgeRestrictionImage W' j' 2 := by
  rw [fromCompactification_hodgeClasses W j h P,
    compactHodgeRestrictionImage_eq_of_commonOpen j j' hI hA hS 2 hd]

theorem compactHodgeRestrictionImage_map {T : CS} (f : T ⟶ U) (p : ℕ) :
    (compactHodgeRestrictionImage W j p).map (res f (p+p)) =
      compactHodgeRestrictionImage W (f ≫ j) p := by
  change ((W.rationalHodgeClasses p).map (res j (p+p))).map (res f (p+p)) =
    (W.rationalHodgeClasses p).map (res (f ≫ j) (p+p))
  rw [← Submodule.map_comp]
  rw [res_comp]

private theorem restriction_baseChange_eq_zero_iff (x : ℂ ⊗[ℚ] W.rationalCohomology 4) :
    (res j 4).baseChange ℂ x = 0 ↔ ((res j 4).rangeRestrict.baseChange ℂ) x = 0 := by
  let f := res j 4
  have hi : Function.Injective (f.range.subtype.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap f.range.subtype Subtype.val_injective
  have he : f.range.subtype.comp f.rangeRestrict = f := rfl
  change f.baseChange ℂ x = 0 ↔ f.rangeRestrict.baseChange ℂ x = 0
  have hx : f.baseChange ℂ x = f.range.subtype.baseChange ℂ (f.rangeRestrict.baseChange ℂ x) := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, he]
  rw [hx]
  exact ⟨fun h => hi (h.trans (map_zero _).symm), fun h => by rw [h,map_zero]⟩

abbrev compactWeightFourPiece (i : ℕ × ℕ) := pureImagePiece (compactPureFour W) (res j 4) i

/-- The complex image of each Hodge piece agrees under a marked proper
modification whose source has a Hodge-stable restriction kernel. -/
theorem compactWeightFourPiece_eq_of_markedModification {X Y : Variety}
    (f : X.toOver ⟶ Y.toOver) (i : U ⟶ X.toOver) (k : U ⟶ Y.toOver)
    [IsOpenImmersion i.left] [IsOpenImmersion k.left]
    (hSquare : IsPullback (𝟙 U.left) i.left k.left f.left) (hProper : IsProper f.left)
    (hη : f.left (genericPoint X.carrier) = genericPoint Y.carrier)
    (hDegree : f.left.residueDegree (genericPoint X.carrier) ≠ 0)
    (hX : X.complexDimension = 4) (hY : Y.complexDimension = 4)
    (hK : RestrictionKernelStable X i) (pq : ℕ × ℕ) :
    compactWeightFourPiece Y k pq = compactWeightFourPiece X i pq := by
  apply pureImagePiece_eq_of_factor (compactPureFour Y) (compactPureFour X)
    (res k 4) (res i 4) (pullback f 4)
  · have hcomp : i ≫ f = k := Over.OverMorphism.ext (hSquare.w.symm.trans (Category.id_comp _))
    rw [← hcomp, res_comp]
    rfl
  · exact (restriction_range_eq_of_marked_properModification f i k hSquare hProper hη hDegree
      4 4 (by omega) (by omega)).symm
  · rintro q _ ⟨x,hx,rfl⟩
    exact projectiveBettiPure_pullback_piece f 4 (by decide) q.1 q.2 x hx
  · intro q x hx
    exact (restriction_baseChange_eq_zero_iff X i _).mpr
      (hK q _ ((restriction_baseChange_eq_zero_iff X i x).mp hx))

theorem compactFourfoldRestrictionKernelStable (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (hW : W.complexDimension = 4) [Nonempty U.left] [IsOpenImmersion j.left] :
    RestrictionKernelStable W j := by
  intro i x hx
  apply (restriction_baseChange_eq_zero_iff W j _).mp
  exact fourfold_openRestriction_stableHodgeKernel localization W hW j i x
    ((restriction_baseChange_eq_zero_iff W j x).mpr hx)

/-- For the same nonempty smooth open in two projective fourfolds,
the actual bottom-weight Hodge pieces coincide under the lower-dimensional
boundary localization statement. -/
theorem compactWeightFourPiece_eq_of_commonSmoothOpen (loc : ProjectiveBoundaryLocalizationDegreeFive)
    {X Y : Variety} (i : U ⟶ X.toOver) (k : U ⟶ Y.toOver)
    [Nonempty U.left] [IsOpenImmersion i.left] [IsOpenImmersion k.left]
    (hI : IsIntegral U.left) (hS : Smooth U.hom)
    (hX : X.complexDimension = 4) (hY : Y.complexDimension = 4) (pq : ℕ × ℕ) :
    compactWeightFourPiece X i pq = compactWeightFourPiece Y k pq := by
  obtain ⟨D,u,f,g,hu,hf,hg,hF,hG⟩ := projectiveCommonResolutionFromOpenGraph i k hI hS
    X.presentation.projective Y.presentation.projective inferInstance inferInstance
  let : IsOpenImmersion u.left := hu
  obtain ⟨hfη,hfDeg⟩ := genericPoint_residueDegree_one_of_markedPullback u i f hF
  obtain ⟨hgη,hgDeg⟩ := genericPoint_residueDegree_one_of_markedPullback u k g hG
  have hfPos : 0 < f.left.residueDegree (genericPoint D.carrier) := hfDeg.symm ▸ Nat.zero_lt_one
  have hgPos : 0 < g.left.residueDegree (genericPoint D.carrier) := hgDeg.symm ▸ Nat.zero_lt_one
  have hD := (equal_complexDimension_of_degree f hfη hfPos).trans hX
  have hK := compactFourfoldRestrictionKernelStable D u loc hD
  exact (compactWeightFourPiece_eq_of_markedModification f u i hF hf hfη hfPos.ne' hD hX hK pq).trans
    (compactWeightFourPiece_eq_of_markedModification g u k hG hg hgη hgPos.ne' hD hY hK pq).symm

theorem compactWeightFourPiece_eq_of_commonOpen (loc : ProjectiveBoundaryLocalizationDegreeFive)
    {X Y : Variety} (i : U ⟶ X.toOver) (k : U ⟶ Y.toOver)
    [Nonempty U.left] [IsOpenImmersion i.left] [IsOpenImmersion k.left]
    (hI : IsIntegral U.left) (_hA : IsAffine U.left) (hS : Smooth U.hom)
    (hX : X.complexDimension = 4) (hY : Y.complexDimension = 4) (pq : ℕ × ℕ) :
    compactWeightFourPiece X i pq = compactWeightFourPiece Y k pq :=
  compactWeightFourPiece_eq_of_commonSmoothOpen loc i k hI hS hX hY pq

#print axioms fromCompactification
#print axioms fromCompactification_hodgeClasses
#print axioms fromCompactification_compactLift
#print axioms compactHodgeRestrictionImage_map
#print axioms compactWeightFourPiece_eq_of_markedModification
#print axioms compactFourfoldRestrictionKernelStable
#print axioms compactWeightFourPiece_eq_of_commonSmoothOpen
#print axioms compactWeightFourPiece_eq_of_commonOpen

end
end MumfordUpstream.CompactWeightFourQuotient
