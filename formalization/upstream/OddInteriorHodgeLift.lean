import MumfordUpstream.PureHodgeImage

/-! Interior cohomology detects the off-diagonal part of a middle
restriction quotient once the cup pairing is definite on each
off-diagonal Hodge type. -/

namespace MumfordUpstream.PureHodgeTransport

open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V W L : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup L] [Module ℚ L]

private theorem middleImage_contains_interiorRestriction
    (H : Pure V 4) (r : V →ₗ[ℚ] W) (e : L →ₗ[ℚ] V)
    (hLift : ∀ a, ∃ b ∈ H.hodgeClasses 2, r b = r (e a)) :
    ((r.baseChange ℂ).comp (e.baseChange ℂ)).range ≤
      (H.piece 2 2).map (r.baseChange ℂ) := by
  rintro _ ⟨x,rfl⟩
  change r.baseChange ℂ (e.baseChange ℂ x) ∈ (H.piece 2 2).map (r.baseChange ℂ)
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    obtain ⟨b,hb,h⟩ := hLift a
    change (1 : ℂ) ⊗ₜ[ℚ] b ∈ H.piece 2 2 at hb
    refine ⟨c • ((1 : ℂ) ⊗ₜ[ℚ] b), (H.piece 2 2).smul_mem c hb, ?_⟩
    rw [map_smul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, h]
  | add x y hx hy =>
    rw [map_add,map_add]
    exact Submodule.add_mem _ hx hy

private theorem offDiagonal_restriction_zero_of_interiorTests
    (H : Pure V 4) (r : V →ₗ[ℚ] W) (e : L →ₗ[ℚ] V)
    (B : LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] V))
    (hAnn : ∀ x, r.baseChange ℂ x = 0 ↔
      ∀ z ∈ (e.baseChange ℂ).range, B x z = 0)
    (hDual : ∀ z, z ∈ (e.baseChange ℂ).range ↔
      ∀ x, r.baseChange ℂ x = 0 → B x z = 0)
    (hAdj : ∀ i : ℕ × ℕ, ∀ x z,
      B (pureProjector H i x) z = B x (pureProjector H i.swap z))
    (hOff : ∀ (i : ℕ × ℕ), i ≠ (2,2) → ∀ x ∈ H.piece i.1 i.2, x ≠ 0 →
      B x (conjugate V x) ≠ 0)
    (hK : ∀ i x, r.baseChange ℂ x = 0 → r.baseChange ℂ (pureProjector H i x) = 0)
    (hLift : ∀ a, ∃ b ∈ H.hodgeClasses 2, r b = r (e a))
    (i : ℕ × ℕ) (hi : i ≠ (2,2)) (x : ℂ ⊗[ℚ] V) (hx : x ∈ H.piece i.1 i.2) :
    r.baseChange ℂ x = 0 := by
  let E := (e.baseChange ℂ).range
  let R := r.baseChange ℂ
  let Hmid := H.piece 2 2
  have eStable (i : ℕ × ℕ) (z : ℂ ⊗[ℚ] V) (hz : z ∈ E) :
      pureProjector H i z ∈ E := by
    apply (hDual _).mpr
    intro x hx
    have h := hAdj i.swap x z
    rw [Prod.swap_swap] at h
    rw [← h]
    exact (hAnn _).mp (hK _ _ hx) _ hz
  have eOffZero (i : ℕ × ℕ) (hi : i ≠ (2,2)) (z : ℂ ⊗[ℚ] V) (hz : z ∈ E) :
      pureProjector H i z = 0 := by
    have hR : R z ∈ Hmid.map R := by
      obtain ⟨a,rfl⟩ := hz
      exact middleImage_contains_interiorRestriction H r e hLift ⟨a,rfl⟩
    obtain ⟨b,hb,hbz⟩ := hR
    have hd : R (z-b) = 0 := by rw [map_sub,hbz,sub_self]
    have hp := hK i (z-b) hd
    rw [map_sub,pureProjector_apply_of_mem_ne H hb (Ne.symm hi),sub_zero] at hp
    let y := pureProjector H i z
    have hy := pureProjector_mem H i z
    have hcy : conjugate V y ∈ E := by
      obtain ⟨c,hc⟩ := eStable i z hz
      exact ⟨conjugate L c,(baseChange_conjugate e c).trans (congrArg (conjugate V) hc)⟩
    by_contra hne
    exact (hOff i hi y hy hne) ((hAnn _).mp hp _ hcy)
  apply (hAnn _).mpr
  intro z hz
  have h := hAdj i x z
  have hs : i.swap ≠ (2,2) := by
    intro hh
    apply hi
    calc
      i = i.swap.swap := (Prod.swap_swap i).symm
      _ = (2,2) := congrArg Prod.swap hh
  rw [pureProjector_apply_of_mem H i hx,eOffZero i.swap hs z hz, map_zero] at h
  exact h

private theorem map_hodgeClasses_eq_top_of_kills_offDiagonal [FiniteDimensional ℚ V]
    (H : Pure V 4) (P : PurePolarization H) (r : V →ₗ[ℚ] W) (hr : Function.Surjective r)
    (hK : ∀ i x, r.baseChange ℂ x = 0 → r.baseChange ℂ (pureProjector H i x) = 0)
    (hKill : ∀ (i : ℕ × ℕ), i ≠ (2,2) → ∀ x ∈ H.piece i.1 i.2, r.baseChange ℂ x = 0) :
    (H.hodgeClasses 2).map r = ⊤ := by
  let R := r.baseChange ℂ
  rw [map_hodgeClasses_eq_pureQuotient (p := 2) H P r hr hK]
  apply top_unique
  intro w _
  obtain ⟨x,rfl⟩ := hr w
  have hDecomp (v : ℂ ⊗[ℚ] V) : R v = R (pureProjector H (2,2) v) := by
    let A (i : ℕ × ℕ) := H.piece i.1 i.2
    have ht : (⨆ i, A i) = ⊤ :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top A).mp H.isInternal |>.2
    have hv : v ∈ ⨆ i, A i := ht.symm ▸ Submodule.mem_top
    apply Submodule.iSup_induction A (motive := fun z => R z = R (pureProjector H (2,2) z)) hv
    · intro i z hz
      by_cases hi : i = (2,2)
      · subst i
        rw [pureProjector_apply_of_mem H (2,2) hz]
      · rw [pureProjector_apply_of_mem_ne H hz hi,map_zero]
        exact hKill i hi z hz
    · simp only [map_zero]
    · intro a b ha hb
      simp only [map_add, ← ha, ← hb]
  let z := (1 : ℂ) ⊗ₜ[ℚ] x
  change (1 : ℂ) ⊗ₜ[ℚ] r x ∈ (H.piece 2 2).map R
  exact ⟨pureProjector H (2,2) z, pureProjector_mem H (2,2) z,
    (hDecomp z).symm.trans (LinearMap.baseChange_tmul r 1 x)⟩

/-- Every class in a quotient detected by interior tests has a rational
Hodge lift if the interior tests do. The middle cup form need only be
nondegenerate on vectors and conjugates of each off-diagonal type. -/
theorem map_hodgeClasses_eq_top_of_interiorTests [FiniteDimensional ℚ V]
    (H : Pure V 4) (P : PurePolarization H)
    (r : V →ₗ[ℚ] W) (e : L →ₗ[ℚ] V) (hr : Function.Surjective r)
    (B : LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] V))
    (hAnn : ∀ x, r.baseChange ℂ x = 0 ↔
      ∀ z ∈ (e.baseChange ℂ).range, B x z = 0)
    (hDual : ∀ z, z ∈ (e.baseChange ℂ).range ↔
      ∀ x, r.baseChange ℂ x = 0 → B x z = 0)
    (hAdj : ∀ i : ℕ × ℕ, ∀ x z,
      B (pureProjector H i x) z = B x (pureProjector H i.swap z))
    (hOff : ∀ (i : ℕ × ℕ), i ≠ (2,2) → ∀ x ∈ H.piece i.1 i.2, x ≠ 0 →
      B x (conjugate V x) ≠ 0)
    (hK : ∀ i x, r.baseChange ℂ x = 0 → r.baseChange ℂ (pureProjector H i x) = 0)
    (hLift : ∀ a, ∃ b ∈ H.hodgeClasses 2, r b = r (e a)) :
    (H.hodgeClasses 2).map r = ⊤ :=
  map_hodgeClasses_eq_top_of_kills_offDiagonal H P r hr hK
    (offDiagonal_restriction_zero_of_interiorTests H r e B hAnn hDual hAdj hOff hK hLift)

#print axioms map_hodgeClasses_eq_top_of_interiorTests

end
end MumfordUpstream.PureHodgeTransport
