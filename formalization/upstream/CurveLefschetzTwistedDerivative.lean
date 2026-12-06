import OAI.Analysis.HodgeTheory.Decomposition.TwistedDolbeault

/-! The twisted exterior derivative vanishes on closed pure-type forms. -/

namespace Mumford.Betti

open OAI.Analysis.DifferentialForms.Manifold
open OAI.Analysis.DifferentialForms.Manifold.DolbeaultLocal
open OAI.Analysis.HodgeTheory.Decomposition.CovectorSymbolAction.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.TwistedDolbeault.Constructions
open scoped Topology

noncomputable section

theorem twistedExteriorDerivative_eq_zero_of_closed_pure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {p q : ℕ} {a : Basic.RawForm E (p + q)} {x : E}
    (ha : DifferentiableAt ℝ a x) (hp : ∀ᶠ y in 𝓝 x, Bidegree.HasBidegree E p q (a y))
    (hd : extDeriv a x = 0) :
    twistedExteriorDerivative (p + q) (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) a x = 0 := by
  rw [twistedExteriorDerivative_eq_dolbeault]
  conv_rhs => rw [← smul_zero Complex.I]
  apply congrArg ((Complex.I : ℂ) • ·)
  apply ContinuousAlternatingMap.ext
  intro v
  let i := Units.mk0 Complex.I Complex.I_ne_zero
  let c := Bidegree.bidegreeCharacter p q i
  have hv := congrArg (fun b : Basic.FormValue E (p + q + 1) => b (fun k => (i : ℂ) • v k))
    ((extDerivPrime_add_extDerivDoublePrime a x).trans hd)
  change extDerivPrime a x (fun k => (i : ℂ) • v k) + extDerivDoublePrime a x (fun k => (i : ℂ) • v k) = 0 at hv
  rw [extDerivPrime_bidegree_character ha hp, extDerivDoublePrime_bidegree_character ha hp,
    bidegreeCharacter_succ_left, bidegreeCharacter_succ_right] at hv
  change ((Complex.I * c) * extDerivPrime a x v) + ((star Complex.I * c) * extDerivDoublePrime a x v) = 0 at hv
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  rw [hI] at hv
  have hc : c ≠ 0 := by
    unfold c Bidegree.bidegreeCharacter
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (pow_ne_zero _ (by simp))
  have hz : (Complex.I * c) * (extDerivPrime a x v - extDerivDoublePrime a x v) = 0 := by
    linear_combination hv
  exact sub_eq_zero.mpr (sub_eq_zero.mp
    ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero Complex.I_ne_zero hc))).symm

#print axioms twistedExteriorDerivative_eq_zero_of_closed_pure

end
end Mumford.Betti
