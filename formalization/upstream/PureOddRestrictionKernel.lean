import MumfordUpstream.PureHodgeImage
import Mumford.OddHodgeQuotientLift

/-! A type-preserving involution retains the Hodge-stable kernel
property after forming the actual restricted odd quotient. -/

namespace MumfordUpstream.PureHodgeTransport

open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped DirectSum TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V O : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup O] [Module ℚ O]
  {n : ℕ} (H : Pure V n)

private theorem pureProjector_commutes_with_typedEnd
    (f : Module.End ℂ (ℂ ⊗[ℚ] V))
    (hf : ∀ i : ℕ × ℕ, ∀ x ∈ H.piece i.1 i.2, f x ∈ H.piece i.1 i.2)
    (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] V) : f (pureProjector H i x) = pureProjector H i (f x) := by
  let A (j : ℕ × ℕ) := H.piece j.1 j.2
  have hTop : (⨆ j, A j) = ⊤ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top A).mp H.isInternal |>.2
  have hx : x ∈ ⨆ j, A j := hTop.symm ▸ Submodule.mem_top
  apply Submodule.iSup_induction A (motive := fun z => f (pureProjector H i z) = pureProjector H i (f z)) hx
  · intro j z hz
    by_cases hji : j = i
    · subst j
      rw [pureProjector_apply_of_mem H i hz, pureProjector_apply_of_mem H i (hf i z hz)]
    · rw [pureProjector_apply_of_mem_ne H hz hji, map_zero,
        pureProjector_apply_of_mem_ne H (hf j z hz) hji]
  · rw [map_zero,map_zero,map_zero]
  · intro x y hx hy
    simp only [map_add,hx,hy]

/-- Base change of the kernel of the actual odd restriction quotient is
stable under every Hodge projector. -/
theorem stableKernel_oddRestrictionQuotient
    (s : Module.End ℚ V) (r : V →ₗ[ℚ] O)
    (hS : ∀ i : ℕ × ℕ, ∀ x ∈ H.piece i.1 i.2, s.baseChange ℂ x ∈ H.piece i.1 i.2)
    (hK : ∀ i x, r.baseChange ℂ x = 0 → r.baseChange ℂ (pureProjector H i x) = 0) :
    ∀ i x, (Mumford.oddRestrictionQuotient s r).baseChange ℂ x = 0 →
      (Mumford.oddRestrictionQuotient s r).baseChange ℂ (pureProjector H i x) = 0 := by
  let p := Mumford.rationalOddPart s
  let pC := p.baseChange ℂ
  let q := Mumford.oddRestrictionQuotient s r
  let iC := (r.comp p).range.subtype.baseChange ℂ
  let _ : Module.Free ℚ ℂ := Module.Free.of_divisionRing ℚ ℂ
  let _ : Module.Flat ℚ ℂ := Module.Flat.of_free
  have hI : Function.Injective iC :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hp (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] V) (hx : x ∈ H.piece i.1 i.2) :
      pC x ∈ H.piece i.1 i.2 := by
    change (Mumford.rationalOddPart s).baseChange ℂ x ∈ _
    rw [Mumford.rationalOddPart, LinearMap.baseChange_smul, LinearMap.baseChange_sub,
      LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
    exact Submodule.smul_of_tower_mem _ (2⁻¹ : ℚ) (Submodule.sub_mem _ hx (hS i x hx))
  have hg (x : ℂ ⊗[ℚ] V) : iC (q.baseChange ℂ x) = r.baseChange ℂ (pC x) := by
    have hEq : ((r.comp p).range.subtype).comp q = r.comp p := rfl
    have hh := congrArg (LinearMap.baseChange ℂ) hEq
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hh
    exact DFunLike.congr_fun hh x
  intro i x hx
  have hn : r.baseChange ℂ (pC x) = 0 := by rw [← hg,hx,map_zero]
  apply hI
  rw [hg, map_zero, pureProjector_commutes_with_typedEnd H pC hp]
  exact hK i (pC x) hn

#print axioms stableKernel_oddRestrictionQuotient

end

end MumfordUpstream.PureHodgeTransport

