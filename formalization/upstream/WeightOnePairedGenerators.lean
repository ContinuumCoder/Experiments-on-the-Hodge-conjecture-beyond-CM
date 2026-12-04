import MumfordUpstream.WeightOneRealCoordinates

/-! # The weight-one structure of a projected geometric subspace -/

namespace Mumford

open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open Mumford.HodgeCircle (coefficientConjugation_smul)

noncomputable section

variable {U V M : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup M] [Module ℂ M]

private theorem coefficientConjugation_mem_span (g : Set (Complexification U))
    (u : Complexification U) (hu : u ∈ Submodule.span ℂ g) :
    coefficientConjugation U u ∈ Submodule.span ℂ (coefficientConjugation U '' g) := by
  induction hu using Submodule.span_induction with
  | mem u hu => exact Submodule.subset_span ⟨u,hu,rfl⟩
  | zero => simp
  | add x y hx hy hx' hy' =>
    rw [map_add]
    exact Submodule.add_mem _ hx' hy'
  | smul a x hx hx' =>
    rw [coefficientConjugation_smul]
    exact Submodule.smul_mem _ _ hx'

/-- Conjugate generators of complementary pure types construct the
weight-one Hodge structure after a Tate twist. A rational comparison
is a Hodge map as soon as it preserves the type on the holomorphic
generators. -/
theorem weightOneHodge_of_paired_geometric_generators
    (j : Complexification U →ₗ[ℂ] M) (hj : Function.Injective j)
    (P Q : Submodule ℂ M) (hPQ : Disjoint P Q) (g : Set (Complexification U))
    (hP : ∀ u ∈ g, j u ∈ P) (hQ : ∀ u ∈ g, j (coefficientConjugation U u) ∈ Q)
    (hgen : Submodule.span ℂ g ⊔ Submodule.span ℂ (coefficientConjugation U '' g) = ⊤)
    (J : WeightOneHodgeStructure V) (f : U →ₗ[ℚ] V)
    (hf : ∀ u ∈ g, f.baseChange ℂ u ∈ J.holomorphic) :
    ∃ H : WeightOneHodgeStructure U, H.holomorphic = P.comap j ∧
      H.antiholomorphic = Q.comap j ∧ IsHodgeMap H J f := by
  let L := Submodule.span ℂ g
  let R := Submodule.span ℂ (coefficientConjugation U '' g)
  have hL : L ≤ P.comap j := Submodule.span_le.mpr hP
  have hR : R ≤ Q.comap j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    exact hQ u hu
  have hdisj : Disjoint L R := by
    apply Submodule.disjoint_def.mpr
    intro u hu hv
    have hzero := Submodule.disjoint_def.mp hPQ _ (hL hu) (hR hv)
    exact hj (hzero.trans (map_zero j).symm)
  have hconj (u : Complexification U) : coefficientConjugation U u ∈ R ↔ u ∈ L := by
    constructor
    · intro hu
      have h := coefficientConjugation_mem_span (coefficientConjugation U '' g) (coefficientConjugation U u) hu
      rw [coefficientConjugation_involutive, Set.image_image] at h
      simpa only [Function.comp_apply, coefficientConjugation_involutive, Set.image_id'] using h
    · exact coefficientConjugation_mem_span g u
  let H : WeightOneHodgeStructure U :=
    { holomorphic := L
      antiholomorphic := R
      complementary := ⟨hdisj, codisjoint_iff.mpr hgen⟩
      conjugate_mem := hconj }
  have hspan (u : Complexification U) : u ∈ L ⊔ R := by
    rw [hgen]
    trivial
  have h₁ : L = P.comap j := by
    apply le_antisymm hL
    intro u hu
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (hspan u)
    have hs : j (x + y) ∈ P := hu
    have hpx : j x ∈ P := hL hx
    have hpy : j y ∈ P := by
      rw [map_add] at hs
      exact (P.add_mem_iff_right hpx).mp hs
    have hy₀ : y = 0 := hj ((Submodule.disjoint_def.mp hPQ _ hpy (hR hy)).trans (map_zero j).symm)
    simpa only [hy₀, add_zero] using hx
  have h₂ : R = Q.comap j := by
    apply le_antisymm hR
    intro u hu
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (hspan u)
    have hs : j (x + y) ∈ Q := hu
    have hqy : j y ∈ Q := hR hy
    have hqx : j x ∈ Q := by
      rw [map_add] at hs
      exact (Q.add_mem_iff_left hqy).mp hs
    have hx₀ : x = 0 := hj ((Submodule.disjoint_def.mp hPQ _ (hL hx) hqx).trans (map_zero j).symm)
    simpa only [hx₀, zero_add] using hy
  refine ⟨H,h₁,h₂,fun x hx => ?_⟩
  exact (Submodule.span_le.mpr hf : L ≤ J.holomorphic.comap (f.baseChange ℂ)) hx

#print axioms weightOneHodge_of_paired_geometric_generators

/-- A family of active-line maps and its conjugate generate the whole
subspace. Splitting only the active coordinate gives the generators of
each pure type and hence the desired Hodge comparison. -/
theorem weightOneHodge_of_active_line_family {I L : Type*} [AddCommGroup L] [Module ℂ L]
    (j : Complexification U →ₗ[ℂ] M) (hj : Function.Injective j)
    (P Q : Submodule ℂ M) (hPQ : Disjoint P Q)
    (p : I → L →ₗ[ℂ] Complexification U)
    (M₁ M₂ : Submodule ℂ L) (hCompl : IsCompl M₁ M₂)
    (hgen : let t : Set (Complexification U) := {u | ∃ i x, p i x = u}
      Submodule.span ℂ (t ∪ (coefficientConjugation U '' t)) = ⊤)
    (hpos : ∀ i x, x ∈ M₁ → j (p i x) ∈ P ∧ j (coefficientConjugation U (p i x)) ∈ Q)
    (hneg : ∀ i x, x ∈ M₂ → j (p i x) ∈ Q ∧ j (coefficientConjugation U (p i x)) ∈ P)
    (J : WeightOneHodgeStructure V) (f : U →ₗ[ℚ] V)
    (hfpos : ∀ i x, x ∈ M₁ → f.baseChange ℂ (p i x) ∈ J.holomorphic)
    (hfneg : ∀ i x, x ∈ M₂ → f.baseChange ℂ (coefficientConjugation U (p i x)) ∈ J.holomorphic) :
    ∃ H : WeightOneHodgeStructure U, H.holomorphic = P.comap j ∧
      H.antiholomorphic = Q.comap j ∧ IsHodgeMap H J f := by
  let g₁ : Set (Complexification U) := {u | ∃ i x, x ∈ M₁ ∧ p i x = u}
  let g₂ : Set (Complexification U) := {u | ∃ i x, x ∈ M₂ ∧ p i x = u}
  let g := g₁ ∪ (coefficientConjugation U '' g₂)
  have hg₁ (v : Complexification U) (hv : v ∈ g) : j v ∈ P := by
    rcases hv with ⟨i,x,hx,rfl⟩ | ⟨u,⟨i,x,hx,rfl⟩,rfl⟩
    · exact (hpos i x hx).1
    · exact (hneg i x hx).2
  have hg₂ (v : Complexification U) (hv : v ∈ g) : j (coefficientConjugation U v) ∈ Q := by
    rcases hv with ⟨i,x,hx,rfl⟩ | ⟨u,⟨i,x,hx,rfl⟩,rfl⟩
    · exact (hpos i x hx).2
    · rw [coefficientConjugation_involutive]
      exact (hneg i x hx).1
  let G₁ := Submodule.span ℂ g
  let G₂ := Submodule.span ℂ (coefficientConjugation U '' g)
  let G := G₁ ⊔ G₂
  have hL₁ (i : I) (x : L) (hx : x ∈ M₁) : p i x ∈ G₁ :=
    Submodule.subset_span (Or.inl ⟨i,x,hx,rfl⟩)
  have hL₂ (i : I) (x : L) (hx : x ∈ M₂) : coefficientConjugation U (p i x) ∈ G₁ :=
    Submodule.subset_span (Or.inr ⟨p i x,⟨i,x,hx,rfl⟩,rfl⟩)
  have hR₁ (i : I) (x : L) (hx : x ∈ M₁) : coefficientConjugation U (p i x) ∈ G₂ :=
    Submodule.subset_span ⟨p i x,Or.inl ⟨i,x,hx,rfl⟩,rfl⟩
  have hR₂ (i : I) (x : L) (hx : x ∈ M₂) : p i x ∈ G₂ :=
    Submodule.subset_span ⟨coefficientConjugation U (p i x),
      Or.inr ⟨p i x,⟨i,x,hx,rfl⟩,rfl⟩,coefficientConjugation_involutive _ _⟩
  have hAll (i : I) (x : L) : p i x ∈ G ∧ coefficientConjugation U (p i x) ∈ G := by
    have hx : x ∈ M₁ ⊔ M₂ := by
      rw [hCompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, map_add]
    have h₁ : G₁ ≤ G := le_sup_left
    have h₂ : G₂ ≤ G := le_sup_right
    exact ⟨G.add_mem (h₁ (hL₁ i a ha)) (h₂ (hR₂ i b hb)),
      G.add_mem (h₂ (hR₁ i a ha)) (h₁ (hL₂ i b hb))⟩
  have hG : G = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply Submodule.span_le.mpr
    rintro _ (⟨i,x,rfl⟩ | ⟨u,⟨i,x,rfl⟩,rfl⟩)
    · exact (hAll i x).1
    · exact (hAll i x).2
  refine weightOneHodge_of_paired_geometric_generators j hj P Q hPQ g hg₁ hg₂ hG J f ?_
  rintro _ (⟨i,x,hx,rfl⟩ | ⟨u,⟨i,x,hx,rfl⟩,rfl⟩)
  · exact hfpos i x hx
  · exact hfneg i x hx

#print axioms weightOneHodge_of_active_line_family

end

end Mumford
