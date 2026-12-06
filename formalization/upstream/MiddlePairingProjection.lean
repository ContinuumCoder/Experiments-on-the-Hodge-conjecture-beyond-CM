import MumfordUpstream.BettiPushforward
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe

/-! Nondegeneracy on the tested classes supplies a self-adjoint projector
with no choice of a group presentation of its image. -/

namespace Mumford.Betti

open Module OAI.AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A subspace on which the middle cup pairing is nondegenerate has a
rational self-adjoint projection from the actual cohomology of the
fivefold. Its range is the given subspace. -/
theorem exists_selfAdjointProjection_of_middlePairing
    {X : Variety} (hX : X.complexDimension = 5)
    {U : Type} [AddCommGroup U] [Module ℚ U]
    (i : U →ₗ[ℚ] X.rationalCohomology 5)
    (hND : ∀ x : U, (∀ y : U, pairing X 5 5 (by simp [hX]) (i y) (i x) = 0) → x = 0) :
    ∃ P : Module.End ℚ (X.rationalCohomology 5), P.comp i = i ∧ P.range = i.range ∧
      ∀ x y, pairing X 5 5 (by simp [hX]) (P x) y = pairing X 5 5 (by simp [hX]) x (P y) := by
  let W := X.rationalCohomology 5
  let B := pairingLinear X 5 5 (by simp [hX])
  let L : W →ₗ[ℚ] Module.Dual ℚ U := B.flip.compl₁₂ LinearMap.id i
  let T := L.comp i
  have hT : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro u hu
    change u = 0
    apply hND
    intro v
    have h := DFunLike.congr_fun (LinearMap.mem_ker.mp hu) v
    exact h
  let : FiniteDimensional ℚ W :=
    OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness.integralProjective_cohomology_finite X 5
  have hi : Function.Injective i := fun u v h => hT (congrArg L h)
  let : FiniteDimensional ℚ U := FiniteDimensional.of_injective i hi
  let E := LinearEquiv.ofBijective T ⟨hT,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℚ) (V := U)).symm).mp hT⟩
  let q (x : W) := E.symm (L x)
  let P := i.comp (E.symm.toLinearMap.comp L)
  have hFix (u : U) : P (i u) = i u := by
    change i (E.symm (E u)) = i u
    rw [E.symm_apply_apply]
  have hRange : P.range = i.range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨q x,rfl⟩
    · rintro _ ⟨u,rfl⟩
      exact ⟨i u,hFix u⟩
  have hProject (u : U) (x : W) : B (i u) (P x) = B (i u) x := by
    have h := DFunLike.congr_fun (E.apply_symm_apply (L x)) u
    exact h
  have hAlt (a b : W) : B a b = -B b a := by
    change pairing X 5 5 (by simp [hX]) a b = -pairing X 5 5 (by simp [hX]) b a
    have h := pairing_middle_graded_comm X 5 (by simp [hX]) a b
    norm_num at h
    exact h
  refine ⟨P,LinearMap.ext hFix,hRange,fun x y => ?_⟩
  change B (P x) y = B x (P y)
  calc
    _ = B (P x) (P y) := (hProject (q x) y).symm
    _ = -B (P y) (P x) := hAlt _ _
    _ = -B (P y) x := congrArg Neg.neg (hProject (q y) x)
    _ = _ := (hAlt x (P y)).symm

#print axioms exists_selfAdjointProjection_of_middlePairing

end
end Mumford.Betti
