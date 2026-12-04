import MumfordUpstream.WeightOneIsogenyComparison

/-! For a polarized weight-one structure with two conjugate characters,
the holomorphic subspace in one character determines the other. -/

namespace Mumford

open Module
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

def weightOneCharacter (T : End ℚ U) (c : ℂ) : Submodule ℂ (Complexification U) :=
  (T.baseChange ℂ - c • LinearMap.id).ker

theorem mem_weightOneCharacter {T : End ℚ U} {c : ℂ} {x : Complexification U} :
    x ∈ weightOneCharacter T c ↔ T.baseChange ℂ x = c • x :=
  sub_eq_zero

private theorem character_conjugate {T : End ℚ U} {c : ℂ} {x : Complexification U}
    (hx : x ∈ weightOneCharacter T c) : coefficientConjugation U x ∈ weightOneCharacter T (star c) := by
  rw [mem_weightOneCharacter, baseChange_coefficientConjugation, mem_weightOneCharacter.mp hx,
    EmbeddingHodgeType.CM.coefficientConjugation_smul]

theorem character_hodge_split (H : WeightOneHodgeStructure U) (T : End ℚ U)
    (hT : IsHodgeMap H H T) (z : ℂ) :
    (H.holomorphic ⊓ weightOneCharacter T z) ⊔ (H.antiholomorphic ⊓ weightOneCharacter T z) =
      weightOneCharacter T z := by
  let P := H.holomorphic
  let Q := H.antiholomorphic
  let D := T.baseChange ℂ
  apply le_antisymm (sup_le inf_le_right inf_le_right)
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ P ⊔ Q from H.complementary.sup_eq_top ▸ Submodule.mem_top)
  have hSum : (D u - z • u) + (D v - z • v) = 0 := by
    rw [← add_sub_add_comm, ← map_add, ← smul_add]
    exact sub_eq_zero.mpr (mem_weightOneCharacter.mp hx)
  have huP : D u - z • u ∈ P := P.sub_mem (hT u hu) (P.smul_mem z hu)
  have hvQ : D v - z • v ∈ Q := Q.sub_mem (hT.map_antiholomorphic hv) (Q.smul_mem z hv)
  have huQ : D u - z • u ∈ Q := (eq_neg_iff_add_eq_zero.mpr hSum).symm ▸ Q.neg_mem hvQ
  have hu0 := Submodule.disjoint_def.mp H.complementary.disjoint _ huP huQ
  have hv0 : D v - z • v = 0 := by simpa only [hu0, zero_add] using hSum
  exact Submodule.mem_sup.mpr ⟨u, ⟨hu, mem_weightOneCharacter.mpr (sub_eq_zero.mp hu0)⟩,
    v, ⟨hv, mem_weightOneCharacter.mpr (sub_eq_zero.mp hv0)⟩, rfl⟩

private theorem holomorphic_character_split (H : WeightOneHodgeStructure U) (T : End ℚ U)
    (hT : IsHodgeMap H H T) (z w : ℂ) (hz : z ≠ w)
    (hSplit : weightOneCharacter T z ⊔ weightOneCharacter T w = ⊤) :
    (H.holomorphic ⊓ weightOneCharacter T z) ⊔ (H.holomorphic ⊓ weightOneCharacter T w) =
      H.holomorphic := by
  let P := H.holomorphic
  let D := T.baseChange ℂ
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  intro x hx
  obtain ⟨u,hu,v,hv,hs⟩ := Submodule.mem_sup.mp
    (show x ∈ weightOneCharacter T z ⊔ weightOneCharacter T w from hSplit ▸ Submodule.mem_top)
  have hDu : D u = z • u := mem_weightOneCharacter.mp hu
  have hDv : D v = w • v := mem_weightOneCharacter.mp hv
  have hEq : (z - w) • u = D x - w • x := by
    rw [← hs,map_add,hDu,hDv,smul_add,sub_smul]
    abel
  have huP : u ∈ P := by
    have h := P.smul_mem (z - w)⁻¹ (hEq ▸ P.sub_mem (hT x hx) (P.smul_mem w hx))
    rwa [inv_smul_smul₀ (sub_ne_zero.mpr hz)] at h
  have hvP : v ∈ P := by
    have h : x - u = v := by rw [← hs, add_sub_cancel_left]
    exact h ▸ P.sub_mem hx huP
  exact Submodule.mem_sup.mpr ⟨u, ⟨huP,hu⟩, v, ⟨hvP,hv⟩, hs⟩

private theorem opposite_character_isotropic (H : WeightOneHodgeStructure U) (T : End ℚ U)
    (hT : IsHodgeMap H H T) (P : CM.Polarization.WeightOnePolarization H)
    (z : ℂ) (v : Complexification U) (hv : v ∈ weightOneCharacter T (star z))
    (h : ∀ u ∈ H.holomorphic ⊓ weightOneCharacter T z, P.form.baseChange ℂ u v = 0) :
    v ∈ H.holomorphic := by
  have hV := character_hodge_split H T hT (star z) ▸ hv
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hV
  let x := coefficientConjugation U w
  have hCx : coefficientConjugation U x = w := coefficientConjugation_involutive U w
  have hxH : x ∈ H.holomorphic := (H.conjugate_mem x).mp (hCx.symm ▸ hw.1)
  have hxE : x ∈ weightOneCharacter T z := by
    have hh := character_conjugate hw.2
    rwa [star_star] at hh
  have hz := h x ⟨hxH,hxE⟩
  rw [map_add, P.holomorphic_isotropic x hxH u hu.1, zero_add] at hz
  have hx0 : x = 0 := by
    by_contra hxne
    have hpos := P.hodge_positive x hxH hxne
    rw [hCx, hz, mul_zero, Complex.zero_re] at hpos
    exact (lt_irrefl 0) hpos
  have hw0 : w = 0 := by rw [← hCx, hx0, map_zero]
  have huH : u ∈ H.holomorphic := hu.1
  rwa [hw0, add_zero]

private theorem map_holomorphic_of_character_period (H : WeightOneHodgeStructure U)
    (J : WeightOneHodgeStructure V) (T : End ℚ U) (S : End ℚ V)
    (hT : IsHodgeMap H H T) (hS : IsHodgeMap J J S)
    (P : CM.Polarization.WeightOnePolarization H) (Q : CM.Polarization.WeightOnePolarization J)
    (z : ℂ) (hz : z ≠ star z)
    (hSplit : weightOneCharacter T z ⊔ weightOneCharacter T (star z) = ⊤)
    (F : Complexification U →ₗ[ℂ] Complexification V)
    (hOpp : ∀ x ∈ weightOneCharacter T (star z), F x ∈ weightOneCharacter S (star z))
    (hL : (H.holomorphic ⊓ weightOneCharacter T z).map F = J.holomorphic ⊓ weightOneCharacter S z)
    (c : ℂ) (hP : ∀ x y, Q.form.baseChange ℂ (F x) (F y) = c * P.form.baseChange ℂ x y) :
    ∀ x ∈ H.holomorphic, F x ∈ J.holomorphic := by
  intro x hx
  have hh := holomorphic_character_split H T hT z (star z) hz hSplit
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (hh.symm ▸ hx)
  have hu' : F u ∈ J.holomorphic ⊓ weightOneCharacter S z := hL ▸ Submodule.mem_map_of_mem hu
  have hv' := opposite_character_isotropic J S hS Q z (F v) (hOpp v hv.2) (by
    intro y hy
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp (hL.symm ▸ hy)
    rw [hP, P.holomorphic_isotropic _ hw.1 _ hv.1, mul_zero])
  rw [map_add]
  exact J.holomorphic.add_mem hu'.1 hv'

/-- Matching one marked holomorphic character and the rational
polarization up to a nonzero scalar matches the whole Hodge structure. -/
theorem weightOneHodgeEquiv_of_character_period (H : WeightOneHodgeStructure U)
    (J : WeightOneHodgeStructure V) (T : End ℚ U) (S : End ℚ V)
    (hT : IsHodgeMap H H T) (hS : IsHodgeMap J J S)
    (P : CM.Polarization.WeightOnePolarization H) (Q : CM.Polarization.WeightOnePolarization J)
    (z : ℂ) (hz : z ≠ star z)
    (hSplit : weightOneCharacter T z ⊔ weightOneCharacter T (star z) = ⊤)
    (F : Complexification U ≃ₗ[ℂ] Complexification V)
    (hF : ∀ x, F (T.baseChange ℂ x) = S.baseChange ℂ (F x))
    (hL : (H.holomorphic ⊓ weightOneCharacter T z).map F.toLinearMap = J.holomorphic ⊓ weightOneCharacter S z)
    (c : ℂ) (hc : c ≠ 0) (hP : ∀ x y, Q.form.baseChange ℂ (F x) (F y) = c * P.form.baseChange ℂ x y) :
    ∀ x, F x ∈ J.holomorphic ↔ x ∈ H.holomorphic := by
  have hχ (w : ℂ) (x : Complexification U) : F x ∈ weightOneCharacter S w ↔ x ∈ weightOneCharacter T w := by
    simp only [mem_weightOneCharacter, ← hF, ← map_smul]
    exact F.injective.eq_iff
  have hFwd := map_holomorphic_of_character_period H J T S hT hS P Q z hz hSplit F.toLinearMap
    (fun x h => (hχ (star z) x).mpr h) hL c hP
  have hSplitJ : weightOneCharacter S z ⊔ weightOneCharacter S (star z) = ⊤ := by
    apply le_antisymm le_top
    intro y _
    obtain ⟨x,rfl⟩ := F.surjective y
    have hx : x ∈ weightOneCharacter T z ⊔ weightOneCharacter T (star z) := hSplit ▸ Submodule.mem_top
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨F u,(hχ z u).mpr hu,F v,(hχ (star z) v).mpr hv,(F.map_add _ _).symm⟩
  have hLJ : (J.holomorphic ⊓ weightOneCharacter S z).map F.symm.toLinearMap = H.holomorphic ⊓ weightOneCharacter T z := by
    rw [← hL, ← Submodule.map_comp, F.symm_comp, Submodule.map_id]
  have hPRev (x y : Complexification V) : P.form.baseChange ℂ (F.symm x) (F.symm y) =
      c⁻¹ * Q.form.baseChange ℂ x y := by
    have h := hP (F.symm x) (F.symm y)
    rw [F.apply_symm_apply, F.apply_symm_apply] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hRev := map_holomorphic_of_character_period J H S T hS hT Q P z hz hSplitJ F.symm.toLinearMap
    (fun x hx => (hχ (star z) (F.symm x)).mp (by simpa only [F.apply_symm_apply] using hx)) hLJ c⁻¹ hPRev
  intro x
  exact ⟨fun h => by simpa only [LinearEquiv.coe_coe, F.symm_apply_apply] using hRev (F x) h, hFwd x⟩

#print axioms weightOneHodgeEquiv_of_character_period

end

end Mumford
