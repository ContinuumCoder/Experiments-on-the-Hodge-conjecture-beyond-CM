import MumfordUpstream.OddInteriorHodgeLift
import MumfordUpstream.PureHodgeImage

/-! Tate quotients detect the Hodge type on the annihilator of their
restriction kernels. -/

namespace MumfordUpstream.PureHodgeTransport

open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {V W T : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup T] [Module ℚ T]

private theorem pure_middle_eq_top_of_rational_classes [FiniteDimensional ℚ V]
    (H : Pure V 4) (h : H.hodgeClasses 2 = ⊤) : H.piece 2 2 = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul c x =>
    have hx : x ∈ H.hodgeClasses 2 := h.symm ▸ Submodule.mem_top
    have hx' : (1 : ℂ) ⊗ₜ[ℚ] x ∈ H.piece 2 2 := hx
    rw [show c ⊗ₜ[ℚ] x = c • ((1 : ℂ) ⊗ₜ[ℚ] x) by simp [TensorProduct.smul_tmul']]
    exact (H.piece 2 2).smul_mem c hx'
  | add x y hx hy => exact (H.piece 2 2).add_mem hx hy

set_option maxHeartbeats 4300000 in
/-- A rational Tate quotient forces each nonmiddle source piece to
vanish under the complexified quotient map. -/
theorem pureTateQuotient_kills_offDiagonal [FiniteDimensional ℚ V]
    (H : Pure V 4) (P : PurePolarization H)
    (r : V →ₗ[ℚ] W) (hSurj : Function.Surjective r)
    (hKer : ∀ i x, r.baseChange ℂ x = 0 → r.baseChange ℂ (pureProjector H i x) = 0)
    (hTate : (H.hodgeClasses 2).map r = ⊤) (i : ℕ × ℕ) (hi : i ≠ (2,2))
    (x : ℂ ⊗[ℚ] V) (hx : x ∈ H.piece i.1 i.2) : r.baseChange ℂ x = 0 := by
  let G := pureOfSurjectiveWithStableKernel H r hSurj hKer
  let : FiniteDimensional ℚ W := Module.Finite.of_surjective r hSurj
  have hm := map_hodgeClasses_eq_pureQuotient (p := 2) H P r hSurj hKer
  have hG : G.hodgeClasses 2 = ⊤ := hm.symm.trans hTate
  have hTop := pure_middle_eq_top_of_rational_classes G hG
  have hImage : r.baseChange ℂ x ∈ G.piece i.1 i.2 := ⟨x,hx,rfl⟩
  have hMid : r.baseChange ℂ x ∈ G.piece 2 2 := hTop.symm ▸ Submodule.mem_top
  exact (pureProjector_apply_of_mem G i hImage).symm.trans
    (pureProjector_apply_of_mem_ne G (i := i) (j := (2,2)) hMid (Ne.symm hi))

/-- If its quotient is Tate, the actual annihilator of the restriction
kernel is itself of middle type. -/
theorem pureTateQuotient_interior_middle [FiniteDimensional ℚ V]
    (H : Pure V 4) (P : PurePolarization H) (r : V →ₗ[ℚ] W) (e : T →ₗ[ℚ] V)
    (hSurj : Function.Surjective r)
    (B : LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] V))
    (hAnn : ∀ x, r.baseChange ℂ x = 0 ↔ ∀ z ∈ (e.baseChange ℂ).range, B x z = 0)
    (hDual : ∀ z, z ∈ (e.baseChange ℂ).range ↔ ∀ x, r.baseChange ℂ x = 0 → B x z = 0)
    (hAdj : ∀ i : ℕ × ℕ, ∀ x z, B (pureProjector H i x) z = B x (pureProjector H i.swap z))
    (hOff : ∀ (i : ℕ × ℕ), i ≠ (2,2) → ∀ x ∈ H.piece i.1 i.2, x ≠ 0 → B x (conjugate V x) ≠ 0)
    (hKer : ∀ i x, r.baseChange ℂ x = 0 → r.baseChange ℂ (pureProjector H i x) = 0)
    (hTate : (H.hodgeClasses 2).map r = ⊤) : (e.baseChange ℂ).range ≤ H.piece 2 2 := by
  intro z hz
  have hProjector (i : ℕ × ℕ) : pureProjector H i z ∈ (e.baseChange ℂ).range := by
    apply (hDual _).mpr
    intro x hx
    have h := hAdj i.swap x z
    rw [Prod.swap_swap] at h
    rw [← h]
    exact (hAnn _).mp (hKer _ _ hx) _ hz
  have hZero (i : ℕ × ℕ) (hi : i ≠ (2,2)) : pureProjector H i z = 0 := by
    let v := pureProjector H i z
    have hv := pureProjector_mem H i z
    have hr := pureTateQuotient_kills_offDiagonal H P r hSurj hKer hTate i hi v hv
    have hConj : conjugate V v ∈ (e.baseChange ℂ).range := by
      obtain ⟨a,ha⟩ := hProjector i
      refine ⟨conjugate T a, ?_⟩
      rw [baseChange_conjugate e a,ha]
    by_contra hne
    exact hOff i hi v hv hne ((hAnn _).mp hr _ hConj)
  have he : z - pureProjector H (2,2) z = 0 := by
    apply eq_zero_of_pureProjectors H
    intro i
    rw [map_sub]
    by_cases hi : i = (2,2)
    · subst i
      rw [pureProjector_apply_of_mem H (2,2) (pureProjector_mem H (2,2) z),sub_self]
    · rw [hZero i hi,pureProjector_apply_of_mem_ne H (pureProjector_mem H (2,2) z) (Ne.symm hi),sub_zero]
  exact sub_eq_zero.mp he ▸ pureProjector_mem H (2,2) z

#print axioms pureTateQuotient_kills_offDiagonal
#print axioms pureTateQuotient_interior_middle

end
end MumfordUpstream.PureHodgeTransport
