import MumfordUpstream.CurveRelativeExcision
import OAI.AlgebraicTopology.Duality.Poincare.RelativeCapHomologyNaturality

/-! The cap of a compactly supported cocycle projects to the transverse
relative pair by using the fundamental class on the common support.
The transverse closed set may reach the boundary of the carrying open. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.SupportCup.Constructions
open scoped Manifold

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

private abbrev Q := ModuleCat.of ℚ ℚ

private theorem relativeSubsetHomologyMap_cast (X : TopCat) {A B D : Set X}
    (e : B = D) (h₁ : A ⊆ B) (h₂ : A ⊆ D) (n : ℕ)
    (z : relativeSingularHomology X A n) :
    cast (congrArg (fun S : Set X => ↥(relativeSingularHomology X S n)) e)
      (HomologicalComplex.homologyMap (HomologyWithSupports.Cycles.relativeSubsetChainMap X h₁) n z) =
    HomologicalComplex.homologyMap (HomologyWithSupports.Cycles.relativeSubsetChainMap X h₂) n z := by
  subst D
  rfl

private theorem relativePairHomologyMap_cast {X Y : TopCat} (f : X ⟶ Y)
    {A A' : Set X} {B B' : Set Y} (e : A = A') (e' : B = B')
    (h : Set.MapsTo f A B) (h' : Set.MapsTo f A' B') (n : ℕ)
    (z : relativeSingularHomology X A n) :
    relativeSingularHomologyMap f h' n
      (cast (congrArg (fun S : Set X => ↥(relativeSingularHomology X S n)) e) z) =
    cast (congrArg (fun S : Set Y => ↥(relativeSingularHomology Y S n)) e')
      (relativeSingularHomologyMap f h n z) := by
  subst A'
  subst B'
  rfl

variable (d : ℕ)
variable {M : Type} [TopologicalSpace M] [T2Space M]
variable [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M]

/-- The canonical orientation class on the intersection, expressed in
the relative pair cut out by the union of the two complements. -/
def complexClosedIntersectionClass (n : ℕ) (hn : n = 2 * d)
    (K C : Set M) (hI : IsCompact (K ∩ C)) :
    relativeSingularHomology (TopCat.of M) (Kᶜ ∪ Cᶜ) n :=
  cast (congrArg (fun S : Set M => ↥(relativeSingularHomology (TopCat.of M) S n))
    (Set.compl_inter K C))
    (ComplexManifoldCap.complexCompactClassInDegree d (M := M) n hn
      ⟨K ∩ C, hI⟩)

/-- Restricting orientation from a compact set to its intersection with a
closed transverse cut gives the canonical class of the intersection. -/
theorem complexClosedIntersectionClass_restriction (n : ℕ) (hn : n = 2 * d)
    (K : Compacts M) (C : Set M) (hC : IsClosed C) :
    HomologicalComplex.homologyMap (HomologyWithSupports.Cycles.relativeSubsetChainMap (TopCat.of M)
        (Set.subset_union_left : (K : Set M)ᶜ ⊆ (K : Set M)ᶜ ∪ Cᶜ)) n
      (ComplexManifoldCap.complexCompactClassInDegree d (M := M) n hn K) =
    complexClosedIntersectionClass d n hn (K : Set M) C (K.isCompact.inter_right hC) := by
  let X := TopCat.of M
  let I : Compacts M := ⟨(K : Set M) ∩ C, K.isCompact.inter_right hC⟩
  let hI : I ≤ K := Set.inter_subset_left
  have hres := ComplexManifoldCap.complexCompactClassInDegree_restriction d (M := M) n hn hI
  change (HomologicalComplex.homologyMap
    (HomologyWithSupports.Cycles.relativeSubsetChainMap X (Set.compl_subset_compl.mpr hI)) n)
    (ComplexManifoldCap.complexCompactClassInDegree d (M := M) n hn K) =
    ComplexManifoldCap.complexCompactClassInDegree d (M := M) n hn I at hres
  unfold complexClosedIntersectionClass
  rw [← hres]
  exact (relativeSubsetHomologyMap_cast X (Set.compl_inter (K : Set M) C)
    (Set.compl_subset_compl.mpr hI) Set.subset_union_left n _).symm

/-- Enlarging the first closed support is compatible with the orientation
classes on the two compact intersections. -/
theorem complexClosedIntersectionClass_mono
    (n : ℕ) (hn : n = 2 * d) (K L C : Set M) (hKL : K ⊆ L)
    (hK : IsCompact (K ∩ C)) (hL : IsCompact (L ∩ C)) :
    let X := TopCat.of M
    let h : Lᶜ ∪ Cᶜ ⊆ Kᶜ ∪ Cᶜ := Set.union_subset_union (Set.compl_subset_compl.mpr hKL) (Set.Subset.rfl)
    relativeSingularHomologyMap (𝟙 X) (fun _ hy => h hy) n
      (complexClosedIntersectionClass d n hn L C hL) =
    complexClosedIntersectionClass d n hn K C hK := by
  let X := TopCat.of M
  let h : Lᶜ ∪ Cᶜ ⊆ Kᶜ ∪ Cᶜ := Set.union_subset_union (Set.compl_subset_compl.mpr hKL) (Set.Subset.rfl)
  let hKC : (K ∩ C) ⊆ (L ∩ C) := Set.inter_subset_inter hKL (Set.Subset.rfl)
  let z := ComplexManifoldCap.complexCompactClassInDegree d n hn ⟨L ∩ C,hL⟩
  have hR := ComplexManifoldCap.complexCompactClassInDegree_restriction d (M := M) n hn
    (K := ⟨K ∩ C,hK⟩) (L := ⟨L ∩ C,hL⟩) hKC
  let hpair : Set.MapsTo (𝟙 X) (L ∩ C)ᶜ (K ∩ C)ᶜ :=
    fun _ hy hK => hy (hKC hK)
  have hEq : relativeSingularHomologyMap (𝟙 X) hpair n z =
      ComplexManifoldCap.complexCompactClassInDegree d n hn ⟨K ∩ C,hK⟩ := hR
  have hCast := relativePairHomologyMap_cast (𝟙 X) (Set.compl_inter L C)
    (Set.compl_inter K C) hpair (fun _ hy => h hy) n z
  exact hCast.trans (congrArg
    (cast (congrArg (fun S : Set M => ↥(relativeSingularHomology X S n)) (Set.compl_inter K C))) hEq)

/-- Projecting the actual compact-support cap to a transverse relative
pair is the two-support cap on the canonical orientation of the overlap. -/
theorem complexManifoldCompactSupportCap_transverseProjection
    (p q : ℕ) (hpq : p + q = 2 * d) (K : Compacts M) (C : Set M) (hC : IsClosed C)
    (a : relativeSingularCohomology Q (TopCat.of M) (K : Set M)ᶜ p) :
    HomologicalComplex.homologyMap (relativeScalarChainProjection ℚ (TopCat.of M) Cᶜ) q
      (ComplexManifoldCap.complexManifoldCompactSupportCap d (M := M) p q hpq
        (CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of M) K p a)) =
    SupportRelativeCapHomology.twoSupportRelativeCapHomology (TopCat.of M) (K : Set M)ᶜ Cᶜ
      K.isCompact.isClosed.isOpen_compl hC.isOpen_compl p q a
      (complexClosedIntersectionClass d (p + q) hpq (K : Set M) C (K.isCompact.inter_right hC)) := by
  let X := TopCat.of M
  rw [ComplexManifoldCap.complexManifoldCompactSupportCap_stage_apply d p q hpq K a,
    ← complexClosedIntersectionClass_restriction d (p + q) hpq K C hC]
  exact (SupportRelativeCapHomology.twoSupportRelativeCapHomology_left X (K : Set M)ᶜ Cᶜ
    K.isCompact.isClosed.isOpen_compl hC.isOpen_compl p q a
      (ComplexManifoldCap.complexCompactClassInDegree d (M := M) (p + q) hpq K)).symm

/-- Excision of the common support into an open neighborhood carries
its intrinsic integral orientation to the original orientation. -/
theorem complexClosedIntersectionClass_open
    (n : ℕ) (hn : n = 2 * d) (W : Opens M) (K C : Set M)
    (hI : IsCompact (K ∩ C)) (hW : K ∩ C ⊆ (W : Set M)) :
    let f := subspaceInclusion (TopCat.of M) (W : Set M)
    let h := CompactSupportExcision.Cycles.compactSupport_preimage_isCompact
      (TopCat.of M) (W : Set M) (K ∩ C) hI hW
    relativeSingularHomologyMap f
      (A := (f ⁻¹' K)ᶜ ∪ (f ⁻¹' C)ᶜ) (B := Kᶜ ∪ Cᶜ) (fun _ hx => hx) n
      (complexClosedIntersectionClass d (M := W) n hn (f ⁻¹' K) (f ⁻¹' C) h) =
      complexClosedIntersectionClass d n hn K C hI := by
  let X := TopCat.of M
  let f := subspaceInclusion X (W : Set M)
  let h := CompactSupportExcision.Cycles.compactSupport_preimage_isCompact X (W : Set M) (K ∩ C) hI hW
  let z := ComplexManifoldCap.complexCompactClassInDegree d (M := W) n hn ⟨f ⁻¹' (K ∩ C),h⟩
  have hOpen := CanonicalCapExcisionClass.complexCompactClassInDegree_openExcision_hom
    d W (K ∩ C) hI hW n hn
  rw [CompactSupportExcision.Cycles.compactSupportExcisionHomologyIso_hom] at hOpen
  have hm : relativeSingularHomologyMap f (A := (f ⁻¹' (K ∩ C))ᶜ) (B := (K ∩ C)ᶜ)
      (fun _ hx => hx) n z =
      ComplexManifoldCap.complexCompactClassInDegree d n hn ⟨K ∩ C,hI⟩ := hOpen
  have hCast := relativePairHomologyMap_cast f (Set.compl_inter (f ⁻¹' K) (f ⁻¹' C))
    (Set.compl_inter K C) (fun _ hx => hx) (fun _ hx => hx) n z
  exact hCast.trans (congrArg
    (cast (congrArg (fun S : Set M => ↥(relativeSingularHomology X S n)) (Set.compl_inter K C))) hm)

/-- An integral orientation class on a compact overlap restricts at each
point of that overlap to the canonical point orientation. -/
theorem complexClosedIntersectionClass_atPoint
    (K C : Set M) (hI : IsCompact (K ∩ C)) (x : M) (hx : x ∈ K ∩ C) :
    let X := TopCat.of M
    let h : Kᶜ ∪ Cᶜ ⊆ ({x} : Set M)ᶜ := fun y hy hyx => by
      have he : y = x := Set.mem_singleton_iff.mp hyx
      exact hy.elim (fun hyK => hyK (he.symm ▸ hx.1)) (fun hyC => hyC (he.symm ▸ hx.2))
    relativeSingularHomologyMap (𝟙 X) (fun _ hy => h hy) (2 * d)
      (complexClosedIntersectionClass d (2 * d) rfl K C hI) =
    ComplexChartOrientation.Cycles.complexCanonicalLocalClass (p := d) x := by
  let X := TopCat.of M
  let h : Kᶜ ∪ Cᶜ ⊆ ({x} : Set M)ᶜ := fun y hy hyx => by
    have he : y = x := Set.mem_singleton_iff.mp hyx
    exact hy.elim (fun hyK => hyK (he.symm ▸ hx.1)) (fun hyC => hyC (he.symm ▸ hx.2))
  let z := ComplexManifoldCap.complexCompactClassInDegree d (2 * d) rfl ⟨K ∩ C,hI⟩
  let h' : Set.MapsTo (𝟙 X) (K ∩ C)ᶜ ({x} : Set M)ᶜ := by
    intro y hy hyx
    change y ∈ ({x} : Set M) at hyx
    exact hy ((Set.mem_singleton_iff.mp hyx).symm ▸ hx)
  have hPoint := ComplexCompactFundamental.Cycles.complexCompactFundamentalClass_atPoint d (K ∩ C) hI x hx
  change relativeSingularHomologyMap (𝟙 X)
    h' (2 * d) z =
    ComplexChartOrientation.Cycles.complexCanonicalLocalClass (p := d) x at hPoint
  have hCast := relativePairHomologyMap_cast (𝟙 X) (Set.compl_inter K C)
    (show ({x} : Set M)ᶜ = ({x} : Set M)ᶜ from rfl)
    h' (fun _ hy => h hy) (2 * d) z
  exact hCast.trans hPoint

/-- Extending two wall classes to thicker closed supports does not change
their evaluation against orientation. The original walls meet at one point. -/
theorem complexWallCup_eval_on_enlarged_supports
    (p q : ℕ) (hpq : p + q = 2 * d)
    (K C : Set M) (hK : IsClosed K) (hC : IsClosed C) (hI : IsCompact (K ∩ C))
    (x : M) (hx : x ∈ K ∩ C)
    (A B : Set M) (hA : IsOpen A) (hB : IsOpen B)
    (hKA : Kᶜ ⊆ A) (hCB : Cᶜ ⊆ B) (eAB : A ∪ B = ({x} : Set M)ᶜ)
    (a : relativeSingularCohomology Q (TopCat.of M) A p)
    (b : relativeSingularCohomology Q (TopCat.of M) B q) :
    let X := TopCat.of M
    let f := 𝟙 X
    let hfA : Set.MapsTo f Kᶜ A := fun _ hy => hKA hy
    let hfB : Set.MapsTo f Cᶜ B := fun _ hy => hCB hy
    let z := cast (congrArg (fun S : Set M => ↥(relativeSingularHomology X S (p + q))) eAB.symm)
      (cast (congrArg (fun n => ↥(relativeSingularHomology X ({x} : Set M)ᶜ n)) hpq.symm)
        (ComplexChartOrientation.Cycles.complexCanonicalLocalClass (p := d) x))
    RelativeUniversalCoefficient.relativeRationalHomologyEvaluation X (Kᶜ ∪ Cᶜ) (p + q)
      (twoSupportCohomologyCup X Kᶜ Cᶜ hK.isOpen_compl hC.isOpen_compl p q
        (relativeSingularCohomologyMap Q f hfA p a)
        (relativeSingularCohomologyMap Q f hfB q b))
      (complexClosedIntersectionClass d (p + q) hpq K C hI) =
    RelativeUniversalCoefficient.relativeRationalHomologyEvaluation X (A ∪ B) (p + q)
      (twoSupportCohomologyCup X A B hA hB p q a b) z := by
  let X := TopCat.of M
  let f := 𝟙 X
  let hfA : Set.MapsTo f Kᶜ A := fun _ hy => hKA hy
  let hfB : Set.MapsTo f Cᶜ B := fun _ hy => hCB hy
  let hAB := hfA.union_union hfB
  let top := complexClosedIntersectionClass d (p + q) hpq K C hI
  have hn := twoSupportCohomologyCup_naturality X Kᶜ Cᶜ hK.isOpen_compl hC.isOpen_compl p q
    f A B hA hB hfA hfB a b
  have he := RelativeUniversalCoefficient.relativeRationalHomologyEvaluation_naturality f hAB (p + q)
    (twoSupportCohomologyCup X A B hA hB p q a b) top
  have hPoint := complexClosedIntersectionClass_atPoint d K C hI x hx
  let hP : Set.MapsTo f (Kᶜ ∪ Cᶜ) ({x} : Set M)ᶜ := by
    intro y hy hyx
    change y ∈ ({x} : Set M) at hyx
    have h := Set.mem_singleton_iff.mp hyx
    exact hy.elim (fun hK => hK (h.symm ▸ hx.1)) (fun hC => hC (h.symm ▸ hx.2))
  have hip (n : ℕ) (hn : n = 2 * d) : relativeSingularHomologyMap f hP n
      (complexClosedIntersectionClass d n hn K C hI) =
      cast (congrArg (fun n => ↥(relativeSingularHomology X ({x} : Set M)ᶜ n)) hn.symm)
        (ComplexChartOrientation.Cycles.complexCanonicalLocalClass (p := d) x) := by
    subst n
    exact hPoint
  have hc := relativePairHomologyMap_cast f
    (show Kᶜ ∪ Cᶜ = Kᶜ ∪ Cᶜ from rfl) eAB.symm
    hP hAB (p + q) top
  change relativeSingularHomologyMap f hAB (p + q) top = _ at hc
  have hip' : relativeSingularHomologyMap f hP (p+q) top = _ := hip (p+q) hpq
  rw [hip'] at hc
  exact (congrArg (fun w => RelativeUniversalCoefficient.relativeRationalHomologyEvaluation X
    (Kᶜ ∪ Cᶜ) (p + q) w top) hn).trans
    (he.trans (congrArg (RelativeUniversalCoefficient.relativeRationalHomologyEvaluation X (A ∪ B)
      (p + q) (twoSupportCohomologyCup X A B hA hB p q a b)) hc))

/-- The projection of a compact-support cap to a closed transverse cut is
the pushforward of the relative cap computed in any open containing the
common support. If the open contains the cut, the pushforward is excision. -/
theorem complexManifoldCompactSupportCap_openTransverseProjection
    (p q : ℕ) (hpq : p + q = 2 * d) (W : Opens M) (K : Compacts M)
    (C : Set M) (hC : IsClosed C) (hW : (K : Set M) ∩ C ⊆ W)
    (a : relativeSingularCohomology Q (TopCat.of M) (K : Set M)ᶜ p) :
    let X := TopCat.of M
    let f := subspaceInclusion X (W : Set M)
    let K' : Set W := f ⁻¹' (K : Set M)
    let C' : Set W := f ⁻¹' C
    let hfK : Set.MapsTo f K'ᶜ (K : Set M)ᶜ := fun _ hx => hx
    let hfC : Set.MapsTo f C'ᶜ Cᶜ := fun _ hx => hx
    let hI := K.isCompact.inter_right hC
    let hI' : IsCompact (K' ∩ C') := CompactSupportExcision.Cycles.compactSupport_preimage_isCompact
      X (W : Set M) ((K : Set M) ∩ C) hI hW
    let hK' : IsOpen K'ᶜ := K.isCompact.isClosed.isOpen_compl.preimage f.hom.continuous
    let hC' : IsOpen C'ᶜ := hC.isOpen_compl.preimage f.hom.continuous
    HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ f hfC) q
      (SupportRelativeCapHomology.twoSupportRelativeCapHomology (TopCat.of W) K'ᶜ C'ᶜ
        hK' hC' p q (relativeSingularCohomologyMap Q f hfK p a)
        (complexClosedIntersectionClass d (M := W) (p + q) hpq K' C' hI')) =
    HomologicalComplex.homologyMap (relativeScalarChainProjection ℚ X Cᶜ) q
      (ComplexManifoldCap.complexManifoldCompactSupportCap d (M := M) p q hpq
        (CompactSupportCohomology.compactSupportCohomologyι Q X K p a)) := by
  let X := TopCat.of M
  let f := subspaceInclusion X (W : Set M)
  let K' : Set W := f ⁻¹' (K : Set M)
  let C' : Set W := f ⁻¹' C
  let hfK : Set.MapsTo f K'ᶜ (K : Set M)ᶜ := fun _ hx => hx
  let hfC : Set.MapsTo f C'ᶜ Cᶜ := fun _ hx => hx
  let hI := K.isCompact.inter_right hC
  let hI' : IsCompact (K' ∩ C') := CompactSupportExcision.Cycles.compactSupport_preimage_isCompact
    X (W : Set M) ((K : Set M) ∩ C) hI hW
  let hK' : IsOpen K'ᶜ := K.isCompact.isClosed.isOpen_compl.preimage f.hom.continuous
  let hC' : IsOpen C'ᶜ := hC.isOpen_compl.preimage f.hom.continuous
  have hCap := RelativeCapHomologyNaturality.twoSupportRelativeCapHomology_naturality f hfK hfC
    hK' hC' K.isCompact.isClosed.isOpen_compl hC.isOpen_compl p q a
    (complexClosedIntersectionClass d (M := W) (p + q) hpq K' C' hI')
  refine hCap.trans ?_
  have hOrientation := complexClosedIntersectionClass_open d (p + q) hpq W (K : Set M) C hI hW
  exact (congrArg (SupportRelativeCapHomology.twoSupportRelativeCapHomology X (K : Set M)ᶜ Cᶜ
    K.isCompact.isClosed.isOpen_compl hC.isOpen_compl p q a) hOrientation).trans
    (complexManifoldCompactSupportCap_transverseProjection d p q hpq K C hC a).symm

/-- The local cap is unchanged if the first support is thickened before
the evaluation. This permits the use of two rectangular wall pairs. -/
theorem complexTransverseCap_enlarge_first_support
    (p q : ℕ) (hpq : p + q = 2 * d) (K L C : Set M)
    (hK : IsClosed K) (hL : IsClosed L) (hC : IsClosed C) (hKL : K ⊆ L)
    (hKc : IsCompact (K ∩ C)) (hLc : IsCompact (L ∩ C))
    (a : relativeSingularCohomology Q (TopCat.of M) Kᶜ p) :
    let X := TopCat.of M
    let f := 𝟙 X
    let hL' : Set.MapsTo f Lᶜ Kᶜ := fun _ hy hx => hy (hKL hx)
    SupportRelativeCapHomology.twoSupportRelativeCapHomology X Lᶜ Cᶜ
      hL.isOpen_compl hC.isOpen_compl p q (relativeSingularCohomologyMap Q f hL' p a)
      (complexClosedIntersectionClass d (p + q) hpq L C hLc) =
    SupportRelativeCapHomology.twoSupportRelativeCapHomology X Kᶜ Cᶜ
      hK.isOpen_compl hC.isOpen_compl p q a
      (complexClosedIntersectionClass d (p + q) hpq K C hKc) := by
  let X := TopCat.of M
  let f := 𝟙 X
  let hL' : Set.MapsTo f Lᶜ Kᶜ := fun _ hy hx => hy (hKL hx)
  let hC' : Set.MapsTo f Cᶜ Cᶜ := fun _ hx => hx
  have h := RelativeCapHomologyNaturality.twoSupportRelativeCapHomology_naturality f hL' hC'
    hL.isOpen_compl hC.isOpen_compl hK.isOpen_compl hC.isOpen_compl p q a
      (complexClosedIntersectionClass d (p + q) hpq L C hLc)
  have hId : relativeScalarChainsMap ℚ f hC' = 𝟙 (relativeScalarChains ℚ X Cᶜ) :=
    RelativeScalarChains.Cycles.relativeScalarChainsMap_id ℚ X Cᶜ
  rw [hId, HomologicalComplex.homologyMap_id, ConcreteCategory.id_apply] at h
  exact h.trans (congrArg (SupportRelativeCapHomology.twoSupportRelativeCapHomology X Kᶜ Cᶜ
    hK.isOpen_compl hC.isOpen_compl p q a)
    (complexClosedIntersectionClass_mono d (p + q) hpq K L C hKL hKc hLc))

/-- A homology class on the carrying open has an actual compactly
supported stage for its canonical Poincaré dual. -/
theorem complexCurvePoincareDual_has_compact_stage [SecondCountableTopology M]
    (hDim : 1 + 1 = 2 * d)
    (u : (Evaluation.singularScalarChains (R := ℚ) (TopCat.of M)).homology 1) :
    ∃ (K : Compacts M) (a : relativeSingularCohomology Q (TopCat.of M) (K : Set M)ᶜ 1),
      CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of M) K 1 a =
        (Manifold.complexManifoldPoincareDuality d (M := M) 1 1 hDim).inv u ∧
      ComplexManifoldCap.complexManifoldCompactSupportCap d (M := M) 1 1 hDim
        (CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of M) K 1 a) = u := by
  let E := Manifold.complexManifoldPoincareDuality d (M := M) 1 1 hDim
  obtain ⟨K,a,ha⟩ := CompactSupportColimit.compactSupportedCohomology_exists_stage Q (TopCat.of M) 1 (E.inv u)
  refine ⟨K,a,ha,?_⟩
  rw [ha]
  exact ConcreteCategory.congr_hom E.inv_hom_id u

/-- When a closed transverse cut lies in the crossing neighborhood,
its excision class is exactly the local cap, including after enlarging
the first support to a horizontal band. -/
theorem complexTransverseCap_eq_of_projection
    (p q : ℕ) (hpq : p + q = 2 * d) (W : Opens M) (K : Compacts M)
    (C : Set M) (hC : IsClosed C) (hCW : C ⊆ (W : Set M))
    (a : relativeSingularCohomology Q (TopCat.of M) (K : Set M)ᶜ p)
    (L : Set W) (hL : IsClosed L)
    (hKL : (fun x : W => x.val) ⁻¹' (K : Set M) ⊆ L)
    (hLC : IsCompact (L ∩ (fun x : W => x.val) ⁻¹' C)) :
    let X := TopCat.of M
    let f := subspaceInclusion X (W : Set M)
    let K' : Set W := f ⁻¹' (K : Set M)
    let C' : Set W := f ⁻¹' C
    let hfK : Set.MapsTo f K'ᶜ (K : Set M)ᶜ := fun _ hx => hx
    let hfC : Set.MapsTo f C'ᶜ Cᶜ := fun _ hx => hx
    let hSub : Set.MapsTo (𝟙 (TopCat.of W)) Lᶜ K'ᶜ := fun _ hy hx => hy (hKL hx)
    ∀ z : relativeScalarHomology ℚ (TopCat.of W) C'ᶜ q,
      HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ f hfC) q z =
      HomologicalComplex.homologyMap (relativeScalarChainProjection ℚ X Cᶜ) q
        (ComplexManifoldCap.complexManifoldCompactSupportCap d (M := M) p q hpq
          (CompactSupportCohomology.compactSupportCohomologyι Q X K p a)) →
      SupportRelativeCapHomology.twoSupportRelativeCapHomology (TopCat.of W) Lᶜ C'ᶜ
        hL.isOpen_compl (hC.isOpen_compl.preimage f.hom.continuous) p q
        (relativeSingularCohomologyMap Q (𝟙 (TopCat.of W)) hSub p
          (relativeSingularCohomologyMap Q f hfK p a))
        (complexClosedIntersectionClass d (M := W) (p + q) hpq L C' hLC) = z := by
  let X := TopCat.of M
  let f := subspaceInclusion X (W : Set M)
  let K' : Set W := f ⁻¹' (K : Set M)
  let C' : Set W := f ⁻¹' C
  let hfK : Set.MapsTo f K'ᶜ (K : Set M)ᶜ := fun _ hx => hx
  let hfC : Set.MapsTo f C'ᶜ Cᶜ := fun _ hx => hx
  let G := HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ f hfC) q
  have hCov : (W : Set M) ∪ Cᶜ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ C
    · exact Or.inl (hCW hx)
    · exact Or.inr hx
  have : IsIso G := rationalRelativeCoverHomology_isIso X (W : Set M) Cᶜ W.isOpen hC.isOpen_compl hCov q
  have hInj := (ModuleCat.mono_iff_injective G).mp (inferInstance : Mono G)
  dsimp only
  intro z hz
  have hCW' : (K : Set M) ∩ C ⊆ (W : Set M) := Set.inter_subset_right.trans hCW
  have hI := CompactSupportExcision.Cycles.compactSupport_preimage_isCompact X (W : Set M)
    ((K : Set M) ∩ C) (K.isCompact.inter_right hC) hCW'
  have hK' : IsClosed K' := K.isCompact.isClosed.preimage f.hom.continuous
  have hC' : IsClosed C' := hC.preimage f.hom.continuous
  have hBand := complexTransverseCap_enlarge_first_support d (M := W) p q hpq K' L C'
    hK' hL hC' hKL hI hLC (relativeSingularCohomologyMap Q f hfK p a)
  have hProj := complexManifoldCompactSupportCap_openTransverseProjection d p q hpq W K C hC hCW' a
  exact hBand.trans (hInj (hProj.trans hz.symm))

#print axioms complexClosedIntersectionClass_restriction
#print axioms complexManifoldCompactSupportCap_transverseProjection
#print axioms complexClosedIntersectionClass_atPoint
#print axioms complexWallCup_eval_on_enlarged_supports
#print axioms complexManifoldCompactSupportCap_openTransverseProjection
#print axioms complexTransverseCap_enlarge_first_support
#print axioms complexCurvePoincareDual_has_compact_stage
#print axioms complexTransverseCap_eq_of_projection

end

end MumfordUpstream
