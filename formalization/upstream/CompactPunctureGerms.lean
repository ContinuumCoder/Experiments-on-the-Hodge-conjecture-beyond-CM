import MumfordUpstream.FiberBettiStalk
import OAI.AlgebraicTopology.Cohomology.Singular.FiniteCoproduct
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportColimit

/-! On the complement of two points of a compact Hausdorff space, the
image of compactly supported Betti cohomology is exactly the kernel of
the two actual neighborhood germs. -/

namespace MumfordUpstream.CompactPunctureGerms

open CategoryTheory Opposite TopologicalSpace Function
open Mumford.FiberBettiStalk
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open OAI.AlgebraicTopology.Cohomology.Singular.FiniteCoproduct
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportColimit
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n

def bettiNeighborhoodGerm {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) (s : S) :
    H X n ⟶ (fiberBettiPresheaf f n).stalk s :=
  (singularCohomologyPresheafTopIso Q X n).inv ≫
    (fiberBettiPresheaf f n).germ ⊤ s (by trivial)

private theorem topRestriction_comp {X S : TopCat.{0}} (f : X ⟶ S) {V : Opens S}
    (s : V ⟶ (⊤ : Opens S)) :
    (Opens.toTopCat X).map ((Opens.map f).map s) ≫ (Opens.inclusionTopIso X).hom =
      ((Opens.map f).obj V).inclusion' := by
  ext x
  rfl

private theorem composeTopPullback {X S : TopCat.{0}} (f : X ⟶ S) {V : Opens S}
    (s : V ⟶ (⊤ : Opens S)) (n : ℕ) :
    Functor.singularCohomologyPullback Q (Opens.inclusionTopIso X).hom n ≫
      Functor.singularCohomologyPullback Q ((Opens.toTopCat X).map ((Opens.map f).map s)) n =
    Functor.singularCohomologyPullback Q ((Opens.map f).obj V).inclusion' n := by
  let i := (Opens.toTopCat X).map ((Opens.map f).map s)
  have h := Functor.singularCohomologyPullback_comp Q i (Opens.inclusionTopIso X).hom n
  rw [topRestriction_comp f s] at h
  exact h.symm

theorem bettiNeighborhoodGerm_eq_zero_iff {X S : TopCat.{0}} (f : X ⟶ S)
    (n : ℕ) (s : S) (x : H X n) : bettiNeighborhoodGerm f n s x = 0 ↔
    ∃ V : Opens S, s ∈ V ∧ Functor.singularCohomologyPullback Q ((Opens.map f).obj V).inclusion' n x = 0 := by
  let P := fiberBettiPresheaf f n
  let e : P.obj (op ⊤) ≅ H X n := singularCohomologyPresheafTopIso Q X n
  let y : P.obj (op ⊤) := e.inv x
  let z : P.obj (op ⊤) := 0
  let ht : s ∈ (⊤ : Opens S) := trivial
  let g := P.germ ⊤ s ht
  constructor
  · intro h
    change g y = 0 at h
    have hy : g y = g z := h.trans g.hom.map_zero.symm
    obtain ⟨V,hV,i,i',hEq⟩ := P.germ_eq s ht ht y z hy
    rw [show z = 0 from rfl, map_zero] at hEq
    let j := (Opens.toTopCat X).map ((Opens.map f).map i)
    change Functor.singularCohomologyPullback Q j n
      (Functor.singularCohomologyPullback Q (Opens.inclusionTopIso X).hom n x) = 0 at hEq
    exact ⟨V,hV,(ConcreteCategory.congr_hom (composeTopPullback f i n) x).symm.trans hEq⟩
  · rintro ⟨V,hV,hx⟩
    let i : V ⟶ (⊤ : Opens S) := homOfLE le_top
    have h := P.germ_res i s hV
    change g y = 0
    have hy := (ConcreteCategory.congr_hom (composeTopPullback f i n) x).trans hx
    change P.map i.op y = 0 at hy
    rw [← ConcreteCategory.congr_hom h y, ConcreteCategory.comp_apply, hy,map_zero]

private theorem opensPullback_zero_of_le {X : TopCat.{0}} {A B : Opens X} (h : A ≤ B)
    (n : ℕ) {x : H X n} (hx : Functor.singularCohomologyPullback Q B.inclusion' n x = 0) :
    Functor.singularCohomologyPullback Q A.inclusion' n x = 0 := by
  let i := (Opens.toTopCat X).map (homOfLE h)
  have hi : i ≫ B.inclusion' = A.inclusion' := by ext y; rfl
  rw [← hi, Functor.singularCohomologyPullback_comp, ConcreteCategory.comp_apply, hx, map_zero]

private theorem subspaceRestriction_iUnion_eq_zero {X : TopCat.{0}} {ι : Type}
    (D : ι → Set X) (hOpen : ∀ i, IsOpen (D i)) (hDis : Pairwise (Disjoint on D))
    (n : ℕ) (x : H X n) (hx : ∀ i, subspaceCohomologyRestriction Q X (D i) n x = 0) :
    subspaceCohomologyRestriction Q X (⋃ i, D i) n x = 0 := by
  let Y : ι → TopCat := fun i => TopCat.of (D i)
  let e := Equiv.ofBijective (Set.sigmaToiUnion D) (Set.sigmaToiUnion_bijective D hDis)
  let E : TopCat.of (Σ i, Y i) ≅ TopCat.of ↥(⋃ i, D i) := TopCat.isoOfHomeo
    (e.toHomeomorphOfContinuousOpen
      (continuous_sigma_iff.mpr (fun i => continuous_subtype_val.subtype_mk _))
      (isOpenMap_sigma.mpr (fun i =>
        (Topology.IsOpenEmbedding.inclusion (Set.subset_iUnion D i)
          ((hOpen i).preimage continuous_subtype_val)).isOpenMap)))
  let F := Functor.singularCohomologyFunctor Q n
  let u := Functor.singularCohomologyPullback Q E.hom n
  let : IsIso u := inferInstanceAs (IsIso (F.map E.hom.op))
  apply (ConcreteCategory.bijective_of_isIso u).1
  apply (singularSigmaCohomologyEquiv Y Q n).injective
  funext i
  rw [map_zero u.hom, map_zero, singularSigmaCohomologyEquiv_apply]
  change Functor.singularCohomologyPullback Q (TopCat.sigmaι Y i) n
    (Functor.singularCohomologyPullback Q E.hom n
      (Functor.singularCohomologyPullback Q (subspaceInclusion X (⋃ i, D i)) n x)) = _
  simp only [← ConcreteCategory.comp_apply, ← Functor.singularCohomologyPullback_comp]
  have he : TopCat.sigmaι Y i ≫ E.hom ≫ subspaceInclusion X (⋃ i, D i) =
      subspaceInclusion X (D i) := by
    ext y
    rfl
  rw [he]
  exact hx i

theorem compactSupport_range_eq_two_germ_kernel {S : TopCat.{0}} [CompactSpace S] [T2Space S]
    (U : Opens S) (p q : S) (hpq : p ≠ q)
    (hComplement : ∀ s : S, s ∉ U ↔ s = p ∨ s = q) (n : ℕ) :
    (compactSupportedCohomologyForget Q ((Opens.toTopCat S).obj U) n).hom.range =
      (bettiNeighborhoodGerm U.inclusion' n p).hom.ker ⊓ (bettiNeighborhoodGerm U.inclusion' n q).hom.ker := by
  let X := (Opens.toTopCat S).obj U
  let f : X ⟶ S := U.inclusion'
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨K,z,rfl⟩ := compactSupportedCohomology_exists_stage Q X n x
    have hForget := ConcreteCategory.congr_hom (compactSupportCohomologyι_forget Q X K n) z
    change compactSupportedCohomologyForget Q X n (compactSupportCohomologyι Q X K n z) = _ at hForget
    rw [hForget]
    have hG (s : S) (hs : s ∉ U) : bettiNeighborhoodGerm f n s
        (relativeCohomologyInclusion Q X (K : Set X)ᶜ n z) = 0 := by
      let W : Opens S := ⟨(f '' (K : Set X))ᶜ, ((K.isCompact.image f.hom.continuous).isClosed).isOpen_compl⟩
      have hW : s ∈ W := by
        rintro ⟨u,_,rfl⟩
        exact hs u.property
      refine (bettiNeighborhoodGerm_eq_zero_iff f n s _).mpr ⟨W,hW,?_⟩
      let D := (Opens.map f).obj W
      have hD : (D : Set X) ⊆ (K : Set X)ᶜ := by
        intro u hu huK
        exact hu ⟨u,huK,rfl⟩
      let i : TopCat.of D ⟶ TopCat.of ↥((K : Set X)ᶜ) := TopCat.ofHom
        ⟨fun u => ⟨u.val,hD u.property⟩,continuous_subtype_val.subtype_mk _⟩
      have hi : i ≫ subspaceInclusion X ((K : Set X)ᶜ) = D.inclusion' := by ext u; rfl
      have hz : subspaceCohomologyRestriction Q X (K : Set X)ᶜ n
          (relativeCohomologyInclusion Q X (K : Set X)ᶜ n z) = 0 := by
        have he := ConcreteCategory.congr_hom (relativeCohomologyInclusion_restriction Q X (K : Set X)ᶜ n) z
        change _ = (0 : relativeSingularCohomology Q X (K : Set X)ᶜ n ⟶ _).hom z at he
        simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using he
      rw [← hi, Functor.singularCohomologyPullback_comp, ConcreteCategory.comp_apply]
      change Functor.singularCohomologyPullback Q i n
        (subspaceCohomologyRestriction Q X (K : Set X)ᶜ n (relativeCohomologyInclusion Q X (K : Set X)ᶜ n z)) = _
      rw [hz,map_zero]
    exact ⟨hG p ((hComplement p).mpr (Or.inl rfl)), hG q ((hComplement q).mpr (Or.inr rfl))⟩
  · intro x hx
    obtain ⟨P,hP,hP0⟩ := (bettiNeighborhoodGerm_eq_zero_iff f n p x).mp (LinearMap.mem_ker.mp hx.1)
    obtain ⟨T,hT,hT0⟩ := (bettiNeighborhoodGerm_eq_zero_iff f n q x).mp (LinearMap.mem_ker.mp hx.2)
    obtain ⟨G,J,hG,hJ,hp,hq,hdis⟩ := t2_separation hpq
    let W : Opens S := P ⊓ ⟨G,hG⟩
    let V : Opens S := T ⊓ ⟨J,hJ⟩
    let A := (Opens.map f).obj W
    let B := (Opens.map f).obj V
    have hWA : p ∈ W := ⟨hP,hp⟩
    have hVB : q ∈ V := ⟨hT,hq⟩
    have hAB : Disjoint (A : Set X) (B : Set X) := by
      rw [Set.disjoint_left]
      exact fun u hu hv => Set.disjoint_left.mp hdis hu.2 hv.2
    have hA0 := opensPullback_zero_of_le ((Opens.map f).monotone (inf_le_left : W ≤ P)) n hP0
    have hB0 := opensPullback_zero_of_le ((Opens.map f).monotone (inf_le_left : V ≤ T)) n hT0
    let R : Set S := ((W : Set S) ∪ (V : Set S))ᶜ
    have hRS : R ⊆ U := by
      intro u hu
      by_contra hn
      rcases (hComplement u).mp hn with rfl | rfl
      · exact hu (Or.inl hWA)
      · exact hu (Or.inr hVB)
    have hRc : IsCompact R := (W.isOpen.union V.isOpen).isClosed_compl.isCompact
    let K : Compacts X := ⟨f ⁻¹' R, by
      apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
      change IsCompact (Subtype.val '' (Subtype.val ⁻¹' R : Set U))
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hRS]
      exact hRc⟩
    have hK : (K : Set X)ᶜ = (A : Set X) ∪ (B : Set X) := by
      change (f ⁻¹' ((W : Set S) ∪ (V : Set S))ᶜ)ᶜ = _
      rw [Set.preimage_compl,compl_compl, Set.preimage_union]
      rfl
    let D (i : Bool) : Set X := if i then A else B
    have hD : ⋃ i, D i = (K : Set X)ᶜ := by
      rw [hK]
      ext u
      simp [D, Bool.exists_bool, or_comm]
    have hOpen (i : Bool) : IsOpen (D i) := by
      cases i
      · exact B.isOpen
      · exact A.isOpen
    have hDis : Pairwise (Disjoint on D) := by
      intro i j hij
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact hAB.symm
      · exact hAB
      · exact (hij rfl).elim
    have hDz (i : Bool) : subspaceCohomologyRestriction Q X (D i) n x = 0 := by
      cases i
      · exact hB0
      · exact hA0
    have hZero := subspaceRestriction_iUnion_eq_zero D hOpen hDis n x hDz
    rw [hD] at hZero
    have hRange : x ∈ (relativeCohomologyInclusion Q X (K : Set X)ᶜ n).hom.range :=
      (relativeCohomology_exact_absolute Q X (K : Set X)ᶜ n).moduleCat_range_eq_ker.symm ▸
        LinearMap.mem_ker.mpr hZero
    obtain ⟨z,hz⟩ := hRange
    refine ⟨compactSupportCohomologyι Q X K n z, ?_⟩
    change compactSupportedCohomologyForget Q X n (compactSupportCohomologyι Q X K n z) = x
    rw [← ConcreteCategory.comp_apply, compactSupportCohomologyι_forget]
    exact hz

#print axioms bettiNeighborhoodGerm_eq_zero_iff
#print axioms compactSupport_range_eq_two_germ_kernel

end
end MumfordUpstream.CompactPunctureGerms
