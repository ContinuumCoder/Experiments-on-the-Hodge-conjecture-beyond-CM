import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.NormNum

/-! Odd classes in a common restriction image can be lifted in the odd
part of either compact model. -/

namespace Mumford

noncomputable section

variable {A B O : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup O]
  [Module ℚ A] [Module ℚ B] [Module ℚ O]

theorem exists_odd_lift_of_mem_range
    (s : Module.End ℚ A) (t : Module.End ℚ O) (f : A →ₗ[ℚ] O)
    (hs : s.comp s = LinearMap.id) (hcomm : f.comp s = t.comp f)
    {y : O} (hy : y ∈ f.range) (hOdd : t y = -y) :
    ∃ x, s x = -x ∧ f x = y := by
  obtain ⟨a,rfl⟩ := hy
  let x := (2 : ℚ)⁻¹ • (a - s a)
  have hss : s (s a) = a := DFunLike.congr_fun hs a
  have hfs : f (s a) = -(f a) := (DFunLike.congr_fun hcomm a).trans hOdd
  refine ⟨x, ?_, ?_⟩
  · dsimp only [x]
    rw [map_smul,map_sub,hss,← smul_neg,neg_sub]
  · dsimp only [x]
    rw [map_smul,map_sub,hfs,sub_neg_eq_add,← two_smul ℚ (f a),smul_smul]
    norm_num

/-- A rational Hodge class in the image is detected on an odd lift from
the cubic. The kernel equality needed here is the divisor form of
localization, expressed via the map which realizes the quotient. -/
theorem odd_tate_in_restriction_quotient
    (sA : Module.End ℚ A) (sB : Module.End ℚ B) (sO : Module.End ℚ O)
    (rA : A →ₗ[ℚ] O) (rB : B →ₗ[ℚ] O)
    (hss : sB.comp sB = LinearMap.id)
    (heA : rA.comp sA = sO.comp rA) (heB : rB.comp sB = sO.comp rB)
    (hrange : rA.range ≤ rB.range)
    (tate : Submodule ℚ O)
    (hTate : ∀ b, sB b = -b → rB b ∈ tate)
    (a : A) (ha : sA a = -a) :
    rA a ∈ tate := by
  have hOdd : sO (rA a) = -(rA a) := by
    calc
      _ = rA (sA a) := (DFunLike.congr_fun heA a).symm
      _ = _ := by rw [ha,map_neg]
  obtain ⟨b,hb,h⟩ := exists_odd_lift_of_mem_range sB sO rB hss heB
    (hrange (LinearMap.mem_range_self rA a)) hOdd
  exact h ▸ hTate b hb

#print axioms exists_odd_lift_of_mem_range
#print axioms odd_tate_in_restriction_quotient

end
end Mumford
