import MumfordUpstream.ClippedStraightLift
import MumfordUpstream.CurveTransverseCap
import MumfordUpstream.PolarBoxWallCup
import MumfordUpstream.RelativeWallCupCoefficient
import Mathlib.Analysis.Convex.Contractible

/-! The upward jump of the canonical supported dual to a clipped
straight interval difference. -/

namespace MumfordUpstream

open CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexChartOrientation.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.LocalHomology
open TransverseSquareOrientation
open scoped Manifold

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev square (R : ℝ) := Icc (-R) R ×ˢ Icc (-R) R
private abbrev strip (R : ℝ) := Ioo (-R) R ×ˢ Ioo (-(R/2)) (R/2)

private theorem strip_subset_square {R : ℝ} (hR : 0 < R) : strip R ⊆ square R := by
  rintro z ⟨h₁,h₂⟩
  have hp := (half_lt_self hR).le
  exact ⟨⟨h₁.1.le,h₁.2.le⟩,⟨(neg_le_neg hp).trans h₂.1.le,h₂.2.le.trans hp⟩⟩

private def stripOrigin (R : ℝ) (hR : 0 < R) : strip R :=
  ⟨0,⟨⟨neg_lt_zero.mpr hR,hR⟩,⟨neg_lt_zero.mpr (half_pos hR),half_pos hR⟩⟩⟩

private def stripCoordinate {M : Type} [TopologicalSpace M] {U : Opens M} {W : Opens U}
    {R : ℝ} (e : ↥(strip R) ≃ₜ W) : TopCat.of W ⟶ E :=
  TopCat.ofHom ⟨fun x => planeCoordinates.symm (e.symm x).val,
    planeCoordinates.symm.continuous.comp (continuous_subtype_val.comp e.symm.continuous)⟩

private theorem stripCoordinate_apply_fst {M : Type} [TopologicalSpace M] {U : Opens M} {W : Opens U}
    {R : ℝ} (e : ↥(strip R) ≃ₜ W) (x : W) :
    stripCoordinate e x 0 = (e.symm x).val.1 := rfl

private theorem stripCoordinate_apply_snd {M : Type} [TopologicalSpace M] {U : Opens M} {W : Opens U}
    {R : ℝ} (e : ↥(strip R) ≃ₜ W) (x : W) :
    stripCoordinate e x 1 = (e.symm x).val.2 := rfl

variable {M : Type} [TopologicalSpace M] [T2Space M]

private theorem stripCoordinate_orientation
    (d : ℕ) (hd : d = 1) [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ,Fin d → ℂ) 1 M]
    (U : Opens M) (W : Opens U)
    (P : OpenPartialHomeomorph (ℝ × ℝ) M) (R : ℝ) (hR : 0 < R)
    (hBox : square R ⊆ P.source) (e : ↥(strip R) ≃ₜ W)
    (he : ∀ z : strip R, (e z).val.val = P z.val)
    (h₀ : 0 ∈ (planeCoordinates.toOpenPartialHomeomorph.trans P).source)
    (hOrient : (openPartialLocalHomologyIsoTo (X := E) (Y := TopCat.of M)
        (planeCoordinates.toOpenPartialHomeomorph.trans P) 0 (P 0) h₀ rfl 2).hom
        (FundamentalClass.Singular.standardLocalClass ℤ 2) =
      polarBoxOrientationScale • cast
        (congrArg (fun k => ↥(localSingularHomology (TopCat.of M) (P 0) k))
          (congrArg (2 * ·) hd)) (complexCanonicalLocalClass (p := d) (P 0))) :
    let g := stripCoordinate e
    let x := e (stripOrigin R hR)
    let hx : g x = 0 := by
      change planeCoordinates.symm (e.symm (e (stripOrigin R hR))).val = 0
      rw [e.symm_apply_apply]
      exact planeCoordinates_symm_zero
    ∀ hg : Function.Injective g,
      FundamentalClass.Singular.standardLocalClass ℤ 2 =
        polarBoxOrientationScale • injectiveLocalHomologyMapTo g hg x 0 hx 2
          (cast (congrArg (fun k => ↥(localSingularHomology (TopCat.of W) x k))
            (congrArg (2 * ·) hd)) (complexCanonicalLocalClass (p := d) x)) := by
  subst d
  dsimp only
  intro hg
  let g := stripCoordinate e
  let x := e (stripOrigin R hR)
  let jU := subspaceInclusion (TopCat.of M) (U : Set M)
  let jW := subspaceInclusion (TopCat.of U) (W : Set U)
  let j := jW ≫ jU
  have hJ : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hJx : j x = P 0 := he _
  have hInc : injectiveLocalHomologyMapTo j hJ x (P 0) hJx 2
      (complexCanonicalLocalClass (p := 1) x) = complexCanonicalLocalClass (p := 1) (P 0) := by
    have hW := ComplexOpenOrientation.Cycles.complexCanonicalLocalClass_open_inclusion (p := 1) W x
    have hU := ComplexOpenOrientation.Cycles.complexCanonicalLocalClass_open_inclusion (p := 1) U x.val
    have hComp := injectiveLocalHomologyMapTo_comp jW jU Subtype.val_injective
      Subtype.val_injective x x.val x.val.val rfl rfl 2
    have hBase (y : M) (h : x.val.val = y) :
        injectiveLocalHomologyMapTo j hJ x y h 2
          (complexCanonicalLocalClass (p := 1) x) = complexCanonicalLocalClass (p := 1) y := by
      subst y
      rw [← hComp,ConcreteCategory.comp_apply]
      change (LocalExcision.Cycles.localExcisionHomologyIso (TopCat.of M) (U : Set M)
          x.val.val x.val.property U.isOpen 2).hom
        ((LocalExcision.Cycles.localExcisionHomologyIso (TopCat.of U) (W : Set U)
          x.val x.property W.isOpen 2).hom (complexCanonicalLocalClass (p := 1) x)) = _
      rw [hW,hU]
    exact hBase _ hJx
  have hSource (z : W) : g z ∈ (planeCoordinates.toOpenPartialHomeomorph.trans P).source := by
    refine ⟨Set.mem_univ _,?_⟩
    change planeCoordinates (planeCoordinates.symm (e.symm z).val) ∈ P.source
    rw [planeCoordinates.apply_symm_apply]
    exact hBox (strip_subset_square hR (e.symm z).property)
  have hEq (z : W) : (planeCoordinates.toOpenPartialHomeomorph.trans P) (g z) = j z := by
    change P (planeCoordinates (planeCoordinates.symm (e.symm z).val)) = j z
    rw [planeCoordinates.apply_symm_apply,← he (e.symm z),e.apply_symm_apply]
    rfl
  exact localClass_pullback_of_chart (TopCat.of W) E (TopCat.of M) _ 0 (P 0) h₀ rfl j hJ g hg
    x hJx _ hSource hEq _ _ _ polarBoxOrientationScale hOrient hInc

/-- For a clipped difference in an oriented polar chart, the compactly
supported Poincaré dual has a fixed upward jump across the horizontal
band containing its support. -/
theorem polarBox_clippedDifference_upwardJump
    (d : ℕ) (hd : d = 1) [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ,Fin d → ℂ) 1 M]
    (U : Opens M) (W : Opens U)
    (P : OpenPartialHomeomorph (ℝ × ℝ) M) (R : ℝ) (hR : 0 < R)
    (hBox : square R ⊆ P.source) (e : ↥(strip R) ≃ₜ W)
    (he : ∀ z : strip R, (e z).val.val = P z.val)
    (h₀ : 0 ∈ (planeCoordinates.toOpenPartialHomeomorph.trans P).source)
    (hOrient : (openPartialLocalHomologyIsoTo (X := E) (Y := TopCat.of M)
        (planeCoordinates.toOpenPartialHomeomorph.trans P) 0 (P 0) h₀ rfl 2).hom
        (FundamentalClass.Singular.standardLocalClass ℤ 2) =
      polarBoxOrientationScale • cast
        (congrArg (fun k => ↥(localSingularHomology (TopCat.of M) (P 0) k))
          (congrArg (2 * ·) hd)) (complexCanonicalLocalClass (p := d) (P 0)))
    (K : Compacts U) (C : Set U) (hC : IsClosed C) (hCW : C ⊆ (W : Set U))
    (heC : ∀ z : strip R, (e z).val ∈ C ↔ z.val.1 ∈ Icc (-(R/4)) (R/4))
    (a : relativeSingularCohomology Q (TopCat.of U) (K : Set U)ᶜ 1)
    (v : ℝ) (hv : 0 ≤ v) (hvR : v < R/2)
    (L : Set W) (hLset : L = {x | |(e.symm x).val.2| ≤ v})
    (hL : IsClosed L) (hKL : (fun x : W => x.val) ⁻¹' (K : Set U) ⊆ L)
    (hLC : IsCompact (L ∩ (fun x : W => x.val) ⁻¹' C)) :
    let Z := TopCat.of W
    let j := subspaceInclusion (TopCat.of U) (W : Set U)
    let A := Lᶜ
    let B : Set W := j ⁻¹' Cᶜ
    let hK : Set.MapsTo j (j ⁻¹' (K : Set U))ᶜ (K : Set U)ᶜ := fun _ hu => hu
    let hSub : Set.MapsTo (𝟙 Z) A (j ⁻¹' (K : Set U))ᶜ := fun _ hu hk => hu (hKL hk)
    let aW := relativeSingularCohomologyMap Q (𝟙 Z) hSub 1
      (relativeSingularCohomologyMap Q j hK 1 a)
    let hJ : Set.MapsTo j B Cᶜ := fun _ hu => hu
    ∀ (p : TopCat.I ⟶ Z) (hp₀ : p 0 ∈ B) (hp₁ : p 1 ∈ B),
    (e.symm (p 0)).val = (-(R/2),0) → (e.symm (p 1)).val = (R/2,0) →
    HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ j hJ) 1
      (-ChainRepresentatives.chainClass _ 1 (relativePathCycle p hp₀ hp₁)) =
      HomologicalComplex.homologyMap (relativeScalarChainProjection ℚ (TopCat.of U) Cᶜ) 1
        (ComplexManifoldCap.complexManifoldCompactSupportCap d (M := U) 1 1
          (congrArg (2 * ·) hd).symm
          (CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 a)) →
    ∀ (t : TopCat.I ⟶ Z) (ht₀ : t 0 ∈ A) (ht₁ : t 1 ∈ A),
      (e.symm (t 0)).val.2 < 0 → 0 < (e.symm (t 1)).val.2 →
    relativeHomologyEvaluation Q Z A 1 aW
      (ChainRepresentatives.chainClass _ 1 (relativePathCycle t ht₀ ht₁)) =
        (polarBoxOrientationScale : ℚ) := by
  subst d
  subst L
  intro Z j A B hK hSub aW hJ p hp₀ hp₁ hLeft hRight hProj t ht₀ ht₁ hBelow hAbove
  let g := stripCoordinate e
  let x := e (stripOrigin R hR)
  have hx0 : (e.symm x).val = 0 := congrArg Subtype.val (e.symm_apply_apply _)
  have hg : Function.Injective g := planeCoordinates.symm.injective.comp
    (Subtype.val_injective.comp e.symm.injective)
  have hGx : g x = 0 := by
    change planeCoordinates.symm (e.symm x).val = _
    rw [hx0]
    exact planeCoordinates_symm_zero
  obtain ⟨r,hr₀,hr₁,hSides⟩ := exists_horizontalBand_verticalTestPath (TopCat.of M) U W R v hR hv hvR e
  have hAdef : A = {w : W | v < |(e.symm w).val.2|} := by
    ext w
    change (¬ |(e.symm w).val.2| ≤ v) ↔ v < |(e.symm w).val.2|
    exact not_le
  have hPartsAux (D : Set W) (hD : D = {w : W | v < |(e.symm w).val.2|}) :
      ∀ w : D, ∃ q : TopCat.I ⟶ TopCat.of D,
        q 0 = w ∧ ((q 1).val = r 0 ∨ (q 1).val = r 1) := by
    subst D
    exact hSides
  have hParts := hPartsAux A hAdef
  have hRr : 0 < (v+R/2)/2 := by positivity
  haveI : ContractibleSpace Z := by
    letI : ContractibleSpace (strip R) := ((convex_Ioo (-R) R).prod
      (convex_Ioo (-(R/2)) (R/2))).contractibleSpace ⟨0,(stripOrigin R hR).property⟩
    exact e.symm.contractibleSpace
  have hA : IsOpen A := hL.isOpen_compl
  have hB : IsOpen B := hC.isOpen_compl.preimage j.hom.continuous
  have fA : Set.MapsTo g A (wallComplement 1) := by
    intro w hw hw0
    change (g w) 1 = 0 at hw0
    rw [stripCoordinate_apply_snd] at hw0
    apply hw
    change |(e.symm w).val.2| ≤ v
    rw [hw0,abs_zero]
    exact hv
  have fB : Set.MapsTo g B (wallComplement 0) := by
    intro w hw hw0
    change (g w) 0 = 0 at hw0
    rw [stripCoordinate_apply_fst] at hw0
    apply hw
    change w.val ∈ C
    rw [← e.apply_symm_apply w]
    exact (heC _).mpr (hw0.symm ▸ ⟨neg_nonpos.mpr (by positivity),by positivity⟩)
  obtain ⟨c,hc,hcPath⟩ := exists_wallCocycle_with_pathJumps 0
  obtain ⟨f,hf,hfPath⟩ := exists_wallCocycle_with_pathJumps 1
  let a₀ := RepresentativesNaturality.cochainCocycleMap (relativeSingularCochainsMap Q g fA) 1 f
  let b₀ := RepresentativesNaturality.cochainCocycleMap (relativeSingularCochainsMap Q g fB) 1 c
  let b := Representatives.cochainClass _ 1 b₀
  have hA₀Eval (s : TopCat.I ⟶ Z) (h₀' : (e.symm (s 0)).val.2 < 0)
      (h₁' : 0 < (e.symm (s 1)).val.2) :
      relativeDegreewiseChainDualEquiv Q Z A 1 a₀.val
        ((relativeScalarChainProjection ℚ Z A).f 1 (periodEdge (R := ℚ) s)) = 1 := by
    rw [relativePathCocycle_pullback_evaluation g fA f s,hfPath]
    change coordinateStep (e.symm (s 1)).val.2 - coordinateStep (e.symm (s 0)).val.2 = 1
    simp [coordinateStep,h₀',not_lt.mpr h₁'.le]
  have hR₀ : (e.symm (r 0)).val.2 < 0 := by
    rw [hr₀]
    exact neg_lt_zero.mpr hRr
  have hR₁ : 0 < (e.symm (r 1)).val.2 := by
    rw [hr₁]
    exact hRr
  have hUnit := hA₀Eval r hR₀ hR₁
  -- The actual cap projects to the negative of the clipped horizontal edge.
  let z := complexClosedIntersectionClass 1 (M := W) 2 rfl
    {x | |(e.symm x).val.2| ≤ v} ((fun x : W => x.val) ⁻¹' C) hLC
  have hCap := complexTransverseCap_eq_of_projection 1 1 1 rfl W K C hC hCW a _ hL hKL hLC
    (-ChainRepresentatives.chainClass _ 1 (relativePathCycle p hp₀ hp₁)) hProj
  have hB₀Eval : relativeHomologyEvaluation Q Z B 1 b
    (ChainRepresentatives.chainClass _ 1 (relativePathCycle p hp₀ hp₁)) = 1 := by
    rw [relativeHomologyEvaluation_class_class]
    change relativeDegreewiseChainDualEquiv Q Z B 1 b₀.val
      ((relativeScalarChainProjection ℚ Z B).f 1 (periodEdge (R := ℚ) p)) = 1
    rw [relativePathCocycle_pullback_evaluation g fB c p,hcPath]
    change coordinateStep (e.symm (p 1)).val.1 - coordinateStep (e.symm (p 0)).val.1 = 1
    simp [hLeft,hRight,coordinateStep,neg_lt_zero.mpr (half_pos hR),
      not_lt.mpr (half_pos hR).le]
  have hCap' : SupportRelativeCapHomology.twoSupportRelativeCapHomology Z A B hA hB 1 1 aW z =
      -ChainRepresentatives.chainClass _ 1 (relativePathCycle p hp₀ hp₁) := hCap
  obtain ⟨a',ha'⟩ := Representatives.cochainClass_surjective (relativeSingularCochains Q Z A) 1 aW
  have hClip : relativeHomologyEvaluation Q Z B 1 b
      (SupportRelativeCapHomology.twoSupportRelativeCapHomology Z A B hA hB 1 1
        (Representatives.cochainClass _ 1 a') z) = -1 := by
    rw [ha',hCap',map_neg,hB₀Eval]
  have hxLC : x ∈ ({x | |(e.symm x).val.2| ≤ v} : Set W) ∩ (fun x : W => x.val) ⁻¹' C := by
    refine ⟨?_,(heC _).mpr ⟨neg_nonpos.mpr (by positivity),by positivity⟩⟩
    change |(e.symm x).val.2| ≤ v
    rwa [hx0,show (0 : ℝ × ℝ).2 = 0 from rfl,abs_zero]
  have hAt := complexClosedIntersectionClass_atPoint 1 _ _ hLC x hxLC
  let hX : Set.MapsTo (𝟙 Z) (A ∪ B) ({x}ᶜ : Set W) := by
    intro w hw hwx
    change w ∈ ({x} : Set W) at hwx
    have hEq := Set.mem_singleton_iff.mp hwx
    subst w
    exact hw.elim (fun hw' => hw' hxLC.1) (fun hw' => hw' hxLC.2)
  let hG : Set.MapsTo g ({x}ᶜ : Set W) ({0}ᶜ : Set E) := fun w hw hzero =>
    hw (hg (hzero.trans hGx.symm))
  let fP := hG.comp hX
  have hO := stripCoordinate_orientation 1 rfl U W P R hR hBox e he h₀ hOrient hg
  change FundamentalClass.Singular.standardLocalClass ℤ 2 =
    polarBoxOrientationScale • relativeSingularHomologyMap g hG 2
      (complexCanonicalLocalClass (p := 1) x) at hO
  have hfP : relativeSingularHomologyMap g fP 2 z =
      relativeSingularHomologyMap g hG 2 (complexCanonicalLocalClass (p := 1) x) := by
    have hChain : relativeSingularHomologyMap (𝟙 Z) hX 2 ≫ relativeSingularHomologyMap g hG 2 =
        relativeSingularHomologyMap g fP 2 :=
      (relativeSingularHomologyMap_comp (𝟙 Z) g hX hG 2).trans
        (relativeSingularHomologyMap_congr (Category.id_comp _) _ _ 2)
    have hh := ConcreteCategory.congr_hom hChain z
    rw [ConcreteCategory.comp_apply] at hh
    exact hh.symm.trans (congrArg (relativeSingularHomologyMap g hG 2) hAt)
  have hNorm := reversedWallCup_pullback_evaluation Z g A B hA hB fA fB c f hc hf fP z
    polarBoxOrientationScale polarBoxOrientationScale_ne_zero (hO.trans (congrArg (polarBoxOrientationScale • ·) hfP.symm))
  rw [RepresentativesNaturality.cochainClass_naturality,RepresentativesNaturality.cochainClass_naturality] at hNorm
  have hScaleNe : (polarBoxOrientationScale : ℚ) ≠ 0 := Int.cast_ne_zero.mpr polarBoxOrientationScale_ne_zero
  have hCoeff := relativeWallCap_crossingCoefficient_of_clipped_difference Z A B hA hB r hParts
    a' a₀ hUnit b z (polarBoxOrientationScale : ℚ)⁻¹ (inv_ne_zero hScaleNe) hNorm hClip
  have hCompare := relativeWallClass_eq_smul_of_crossing_evaluation Z A r hParts a' a₀ hUnit
  rw [hCoeff,inv_inv,ha'] at hCompare
  rw [hCompare,map_smul,LinearMap.smul_apply,smul_eq_mul,relativeHomologyEvaluation_class_class]
  change (polarBoxOrientationScale : ℚ) * relativeDegreewiseChainDualEquiv Q Z A 1 a₀.val
    ((relativeScalarChainProjection ℚ Z A).f 1 (periodEdge (R := ℚ) t)) = _
  rw [hA₀Eval t hBelow hAbove,mul_one]

/-- Select the compactly supported dual stage for the actual interval
difference, then use the local computation for every upward crossing
of its horizontal band. -/
theorem exists_polarBox_difference_upwardJump [SecondCountableTopology M]
    (d : ℕ) (hd : d = 1) [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ,Fin d → ℂ) 1 M]
    (P : OpenPartialHomeomorph (ℝ × ℝ) M) (R : ℝ) (hR : 0 < R)
    (hBox : square R ⊆ P.source)
    (h₀ : 0 ∈ (planeCoordinates.toOpenPartialHomeomorph.trans P).source)
    (hOrient : (openPartialLocalHomologyIsoTo (X := E) (Y := TopCat.of M)
        (planeCoordinates.toOpenPartialHomeomorph.trans P) 0 (P 0) h₀ rfl 2).hom
        (FundamentalClass.Singular.standardLocalClass ℤ 2) =
      polarBoxOrientationScale • cast
        (congrArg (fun k => ↥(localSingularHomology (TopCat.of M) (P 0) k))
          (congrArg (2 * ·) hd)) (complexCanonicalLocalClass (p := d) (P 0)))
    (a c : TopCat.I ⟶ TopCat.of M) (hc₀ : c 0 = a 0) (hc₁ : c 1 = a 1)
    (hAxis : ∀ z ∈ square R, P z ∈ Set.range a → z.2 = 0)
    (hAvoid : ∀ s : TopCat.I, c s ∉ P '' square R)
    (τ : ℝ → ℝ) (hτ : Continuous τ) (hτMono : StrictMono τ)
    (hForward : ∀ v ∈ Icc (-R) R,
      ∃ hv : τ v ∈ Icc (0 : ℝ) 1, P (v,0) = a (ULift.up ⟨τ v,hv⟩))
    (hBackward : ∀ z ∈ square R, ∀ w : TopCat.I, P z = a w → w.down.val = τ z.1) :
    ∃ (U : Opens M) (W : Opens U) (e : ↥(strip R) ≃ₜ W)
      (aU cU : TopCat.I ⟶ TopCat.of U) (h₀' : cU 0 = aU 0) (h₁' : cU 1 = aU 1)
      (K : Compacts U) (α : relativeSingularCohomology Q (TopCat.of U) (K : Set U)ᶜ 1)
      (v : ℝ),
      aU ≫ subspaceInclusion (TopCat.of M) (U : Set M) = a ∧
      cU ≫ subspaceInclusion (TopCat.of M) (U : Set M) = c ∧
      (∀ z : strip R, (e z).val.val = P z.val) ∧
      0 ≤ v ∧ v < R/2 ∧
      CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 α =
        (Manifold.complexManifoldPoincareDuality d (M := U) 1 1 (congrArg (2 * ·) hd).symm).inv
          (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) aU cU h₀' h₁')) ∧
      let Z := TopCat.of W
      let j := subspaceInclusion (TopCat.of U) (W : Set U)
      let A := ({w : W | |(e.symm w).val.2| ≤ v} : Set W)ᶜ
      ∃ (hK : Set.MapsTo j A (K : Set U)ᶜ),
      ∀ (t : TopCat.I ⟶ Z) (ht₀ : t 0 ∈ A) (ht₁ : t 1 ∈ A),
        (e.symm (t 0)).val.2 < 0 → 0 < (e.symm (t 1)).val.2 →
        relativeHomologyEvaluation Q Z A 1 (relativeSingularCohomologyMap Q j hK 1 α)
          (ChainRepresentatives.chainClass _ 1 (relativePathCycle t ht₀ ht₁)) =
            (polarBoxOrientationScale : ℚ) := by
  subst d
  obtain ⟨U,W,C,e,aU,cU,h₀',h₁',hC,hCW,ha,hc,hSect,he,heC,p,hp₀,hp₁,hLeft,hRight,hProj⟩ :=
    exists_clipped_straightLift_relative_class (TopCat.of M) P R hR hBox a c hc₀ hc₁
      hAxis hAvoid τ hτ hτMono hForward hBackward
  let u := ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) aU cU h₀' h₁')
  obtain ⟨K,α,hα,hCap⟩ := complexCurvePoincareDual_has_compact_stage 1 (M := U) rfl u
  obtain ⟨v,hv,hvR,hL,hKL,hLC⟩ := exists_compactSupport_horizontalBand (TopCat.of M) U W C
    P R hR hBox e hSect he heC K
  refine ⟨U,W,e,aU,cU,h₀',h₁',K,α,v,ha,hc,he,hv,hvR,hα,?_⟩
  dsimp only
  let Z := TopCat.of W
  let j := subspaceInclusion (TopCat.of U) (W : Set U)
  let L : Set W := {w | |(e.symm w).val.2| ≤ v}
  let hK : Set.MapsTo j Lᶜ (K : Set U)ᶜ := fun _ hu hk => hu (hKL hk)
  refine ⟨hK,?_⟩
  intro t ht₀ ht₁ hBelow hAbove
  let B : Set W := j ⁻¹' Cᶜ
  let hJ : Set.MapsTo j B Cᶜ := fun _ hu => hu
  have hLocal : HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ j hJ) 1
        (-ChainRepresentatives.chainClass _ 1 (relativePathCycle p hp₀ hp₁)) =
      HomologicalComplex.homologyMap (relativeScalarChainProjection ℚ (TopCat.of U) Cᶜ) 1
        (ComplexManifoldCap.complexManifoldCompactSupportCap 1 (M := U) 1 1 rfl
          (CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 α)) := by
    rw [hCap,map_neg]
    exact hProj.symm
  have hJump := polarBox_clippedDifference_upwardJump 1 rfl U W P R hR hBox e he h₀ hOrient
    K C hC hCW heC α v hv hvR L rfl hL hKL hLC p hp₀ hp₁ hLeft hRight hLocal
    t ht₀ ht₁ hBelow hAbove
  let hK' : Set.MapsTo j (j ⁻¹' (K : Set U))ᶜ (K : Set U)ᶜ := fun _ hu => hu
  let hSub : Set.MapsTo (𝟙 Z) Lᶜ (j ⁻¹' (K : Set U))ᶜ := fun _ hu hk => hu (hKL hk)
  have hMap :
      relativeSingularCohomologyMap Q (𝟙 Z) hSub 1 (relativeSingularCohomologyMap Q j hK' 1 α) =
        relativeSingularCohomologyMap Q j hK 1 α := by
    have hRel : relativeSingularCochainsMap Q j hK' ≫ relativeSingularCochainsMap Q (𝟙 Z) hSub =
        relativeSingularCochainsMap Q j hK := by
      simpa only [Category.id_comp] using relativeRationalCochainsMap_comp (𝟙 Z) j hSub hK'
    have he' := congrArg (fun k => HomologicalComplex.homologyMap k 1) hRel
    rw [HomologicalComplex.homologyMap_comp] at he'
    exact ConcreteCategory.congr_hom he' α
  change relativeHomologyEvaluation Q Z Lᶜ 1
    (relativeSingularCohomologyMap Q (𝟙 Z) hSub 1 (relativeSingularCohomologyMap Q j hK' 1 α))
    (ChainRepresentatives.chainClass _ 1 (relativePathCycle t ht₀ ht₁)) = _ at hJump
  rwa [hMap] at hJump

/-- With a prescribed common carrier and one chosen compact dual
stage, the same comparison applies in any of its isolated strips. -/
theorem exists_polarBox_commonStage_upwardJump [SecondCountableTopology M]
    (d : ℕ) (hd : d = 1) [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ,Fin d → ℂ) 1 M]
    (U : Opens M) (K : Compacts U)
    (α : relativeSingularCohomology Q (TopCat.of U) (K : Set U)ᶜ 1)
    (a c : TopCat.I ⟶ TopCat.of U) (hc₀ : c 0 = a 0) (hc₁ : c 1 = a 1)
    (hDual : CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 α =
      (Manifold.complexManifoldPoincareDuality d (M := U) 1 1 (congrArg (2 * ·) hd).symm).inv
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c hc₀ hc₁)))
    (P : OpenPartialHomeomorph (ℝ × ℝ) M) (R : ℝ) (hR : 0 < R)
    (hBox : square R ⊆ P.source)
    (h₀ : 0 ∈ (planeCoordinates.toOpenPartialHomeomorph.trans P).source)
    (hOrient : (openPartialLocalHomologyIsoTo (X := E) (Y := TopCat.of M)
        (planeCoordinates.toOpenPartialHomeomorph.trans P) 0 (P 0) h₀ rfl 2).hom
        (FundamentalClass.Singular.standardLocalClass ℤ 2) =
      polarBoxOrientationScale • cast
        (congrArg (fun k => ↥(localSingularHomology (TopCat.of M) (P 0) k))
          (congrArg (2 * ·) hd)) (complexCanonicalLocalClass (p := d) (P 0)))
    (hSect : ∀ z ∈ square R, P z ∈ U ↔ z.2 ∈ Ioo (-(R/2)) (R/2))
    (hAvoid : ∀ s : TopCat.I, (c s).val ∉ P '' square R)
    (τ : ℝ → ℝ) (hτ : Continuous τ) (hτMono : StrictMono τ)
    (hForward : ∀ v ∈ Icc (-R) R,
      ∃ hv : τ v ∈ Icc (0 : ℝ) 1, P (v,0) = (a (ULift.up ⟨τ v,hv⟩)).val)
    (hBackward : ∀ z ∈ square R, ∀ w : TopCat.I, P z = (a w).val → w.down.val = τ z.1) :
    ∃ (W : Opens U) (e : ↥(strip R) ≃ₜ W) (v : ℝ),
      (∀ z : strip R, (e z).val.val = P z.val) ∧
      0 ≤ v ∧ v < R/2 ∧
      let Z := TopCat.of W
      let j := subspaceInclusion (TopCat.of U) (W : Set U)
      let A := ({w : W | |(e.symm w).val.2| ≤ v} : Set W)ᶜ
      ∃ (hK : Set.MapsTo j A (K : Set U)ᶜ),
      ∀ (t : TopCat.I ⟶ Z) (ht₀ : t 0 ∈ A) (ht₁ : t 1 ∈ A),
        (e.symm (t 0)).val.2 < 0 → 0 < (e.symm (t 1)).val.2 →
        relativeHomologyEvaluation Q Z A 1 (relativeSingularCohomologyMap Q j hK 1 α)
          (ChainRepresentatives.chainClass _ 1 (relativePathCycle t ht₀ ht₁)) =
            (polarBoxOrientationScale : ℚ) := by
  subst d
  let i := subspaceInclusion (TopCat.of M) (U : Set M)
  let aM := a ≫ i
  let cM := c ≫ i
  have hU : Set.range aM ∪ Set.range cM ⊆ U := by
    rintro _ (⟨s,rfl⟩ | ⟨s,rfl⟩)
    · exact (a s).property
    · exact (c s).property
  obtain ⟨W,C,e,a',c',hc'₀,hc'₁,hC,hCW,ha',hc',he,heC,p,hp₀,hp₁,hLeft,hRight,hProj⟩ :=
    exists_clipped_straightLift_relative_class_of_section (TopCat.of M) P R hR hBox aM cM
      (congrArg Subtype.val hc₀) (congrArg Subtype.val hc₁) U hU hSect hAvoid
      τ hτ hτMono hForward hBackward
  have haEq : a' = a := (cancel_mono i).mp ha'
  have hcEq : c' = c := (cancel_mono i).mp hc'
  subst a'
  subst c'
  have hCap : ComplexManifoldCap.complexManifoldCompactSupportCap 1 (M := U) 1 1 rfl
      (CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 α) =
      ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c hc₀ hc₁) := by
    rw [hDual]
    exact (Manifold.complexManifoldPoincareDuality 1 (M := U) 1 1 rfl).inv_hom_id_apply _
  obtain ⟨v,hv,hvR,hL,hKL,hLC⟩ := exists_compactSupport_horizontalBand (TopCat.of M) U W C
    P R hR hBox e hSect he heC K
  refine ⟨W,e,v,he,hv,hvR,?_⟩
  dsimp only
  let Z := TopCat.of W
  let j := subspaceInclusion (TopCat.of U) (W : Set U)
  let L : Set W := {w | |(e.symm w).val.2| ≤ v}
  let hK : Set.MapsTo j Lᶜ (K : Set U)ᶜ := fun _ hu hk => hu (hKL hk)
  refine ⟨hK,?_⟩
  intro t ht₀ ht₁ hBelow hAbove
  let B : Set W := j ⁻¹' Cᶜ
  let hJ : Set.MapsTo j B Cᶜ := fun _ hu => hu
  have hLocal : HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ j hJ) 1
        (-ChainRepresentatives.chainClass _ 1 (relativePathCycle p hp₀ hp₁)) =
      HomologicalComplex.homologyMap (relativeScalarChainProjection ℚ (TopCat.of U) Cᶜ) 1
        (ComplexManifoldCap.complexManifoldCompactSupportCap 1 (M := U) 1 1 rfl
          (CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 α)) := by
    rw [hCap,map_neg]
    exact hProj.symm
  have hJump := polarBox_clippedDifference_upwardJump 1 rfl U W P R hR hBox e he h₀ hOrient
    K C hC hCW heC α v hv hvR L rfl hL hKL hLC p hp₀ hp₁ hLeft hRight hLocal
    t ht₀ ht₁ hBelow hAbove
  let hK' : Set.MapsTo j (j ⁻¹' (K : Set U))ᶜ (K : Set U)ᶜ := fun _ hu => hu
  let hSub : Set.MapsTo (𝟙 Z) Lᶜ (j ⁻¹' (K : Set U))ᶜ := fun _ hu hk => hu (hKL hk)
  have hMap :
      relativeSingularCohomologyMap Q (𝟙 Z) hSub 1 (relativeSingularCohomologyMap Q j hK' 1 α) =
        relativeSingularCohomologyMap Q j hK 1 α := by
    have hRel : relativeSingularCochainsMap Q j hK' ≫ relativeSingularCochainsMap Q (𝟙 Z) hSub =
        relativeSingularCochainsMap Q j hK := by
      simpa only [Category.id_comp] using relativeRationalCochainsMap_comp (𝟙 Z) j hSub hK'
    have he' := congrArg (fun k => HomologicalComplex.homologyMap k 1) hRel
    rw [HomologicalComplex.homologyMap_comp] at he'
    exact ConcreteCategory.congr_hom he' α
  change relativeHomologyEvaluation Q Z Lᶜ 1
    (relativeSingularCohomologyMap Q (𝟙 Z) hSub 1 (relativeSingularCohomologyMap Q j hK' 1 α))
    (ChainRepresentatives.chainClass _ 1 (relativePathCycle t ht₀ ht₁)) = _ at hJump
  rwa [hMap] at hJump

#print axioms stripCoordinate_orientation
#print axioms polarBox_clippedDifference_upwardJump
#print axioms exists_polarBox_difference_upwardJump
#print axioms exists_polarBox_commonStage_upwardJump

end

end MumfordUpstream
