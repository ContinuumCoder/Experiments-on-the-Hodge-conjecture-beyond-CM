import MumfordUpstream.CubicCertifiedParameterRing
import MumfordUpstream.CubicCertifiedOpen
import Mumford.ConstructibleAnalyticAvoidance

/-! The certified parameter ring is integral by density of the actual coefficient open. -/

namespace MumfordUpstream.CubicAmbientTopology

open Mumford.CubicPlaneConfiguration Mumford.ConstructibleAnalyticAvoidance

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

private def planeTuple : CubicPlaneParameter ≃ₜ (PlaneParameter → ℂ) where
  toFun q := Sum.elim (fun j => q.1 j.1 j.2) (fun _ => q.2)
  invFun z := ⟨fun i j => z (.inl (i,j)),z (.inr ())⟩
  left_inv _ := rfl
  right_inv z := by
    funext i
    cases i with
    | inl j => cases j; rfl
    | inr j => cases j; rfl
  continuous_toFun := continuous_pi (fun i => by
    cases i with
    | inl j => exact (continuous_apply j.2).comp ((continuous_apply j.1).comp continuous_fst)
    | inr _ => exact continuous_snd)
  continuous_invFun := (continuous_pi (fun i : Fin 4 => continuous_pi (fun j : Fin 4 =>
    continuous_apply (Sum.inl (i,j) : PlaneParameter)))).prodMk
    (continuous_apply (Sum.inr () : PlaneParameter))

/-- Irreducibility of the coefficient space prevents distinct nonzero
regular functions from having disjoint nonzero loci. -/
theorem certifiedFrameRing_isDomain : IsDomain CertifiedFrameRing := by
  let w : CertifiedCubicPlaneParameter := ⟨cubicWitnessPlaneParameter,cubicWitnessPlaneParameter_mem_certified⟩
  let : Nontrivial CertifiedFrameRing := nontrivial_of_ne (0 : CertifiedFrameRing) 1 (fun h =>
    zero_ne_one ((map_zero (certifiedFrameEval w)).symm.trans ((congrArg (certifiedFrameEval w) h).trans (map_one (certifiedFrameEval w)))))
  rw [isDomain_iff_cancelMulZero_and_nontrivial,isCancelMulZero_iff_noZeroDivisors]
  refine ⟨⟨?_⟩,inferInstance⟩
  intro a b hab
  by_contra h
  push_neg at h
  obtain ⟨p,q,hP⟩ := certifiedFrameEval_isPolynomialQuotient a
  obtain ⟨r,s,hR⟩ := certifiedFrameEval_isPolynomialQuotient b
  have hA : p ≠ 0 := by
    intro hz
    apply h.1
    apply certifiedFrameEval_jointly_injective
    intro x
    have hp : certifiedFrameEval x a = _ := (hP x).2
    rw [hp,hz,map_zero,zero_div,map_zero]
  have hB : r ≠ 0 := by
    intro hz
    apply h.2
    apply certifiedFrameEval_jointly_injective
    intro x
    have hr : certifiedFrameEval x b = _ := (hR x).2
    rw [hr,hz,map_zero,zero_div,map_zero]
  let U := planeTuple '' certifiedCubicPlaneParameters
  have hU : IsOpen U := planeTuple.isOpenMap _ isOpen_certifiedCubicPlaneParameters
  have hN : U.Nonempty := ⟨planeTuple w.val,w.val,w.property,rfl⟩
  obtain ⟨z,⟨x,hx,rfl⟩,hz⟩ := exists_nonzero_evaluation_in_open (p * r) (mul_ne_zero hA hB) hU hN
  let t : CertifiedCubicPlaneParameter := ⟨x,hx⟩
  have hEval : MvPolynomial.eval (certifiedCoordinates t) (p * r) ≠ 0 := by
    have hc : certifiedCoordinates t = planeTuple x := by
      funext i
      cases i <;> simp [certifiedCoordinates,planeTuple,t]
    rwa [hc]
  rw [map_mul,mul_ne_zero_iff] at hEval
  have ht := congrArg (certifiedFrameEval t) hab
  have hp : certifiedFrameEval t a = _ := (hP t).2
  have hr : certifiedFrameEval t b = _ := (hR t).2
  rw [map_mul,map_zero,hp,hr] at ht
  exact (mul_ne_zero (div_ne_zero hEval.1 (hP t).1) (div_ne_zero hEval.2 (hR t).1)) ht

#print axioms certifiedFrameRing_isDomain

end
end MumfordUpstream.CubicAmbientTopology
