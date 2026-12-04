import MumfordUpstream.WeightOneCharacterPeriod
import Mathlib.LinearAlgebra.Projection

/-! The positive dimension in a character of a polarized weight-one
Hodge structure is bounded by its holomorphic dimension. -/

namespace Mumford

open Module OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open HodgeComparison.RationalBilinearConjugation.CM.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

/-- The polarization's real Hermitian metric on the complexified
weight-one module. -/
def weightOnePolarizedMetric {H : WeightOneHodgeStructure U}
    (P : CM.Polarization.WeightOnePolarization H) (x : Complexification U) : ℝ :=
  (Complex.I * P.form.baseChange ℂ x (coefficientConjugation U x)).re

theorem weightOnePolarizedMetric_negative {H : WeightOneHodgeStructure U}
    (P : CM.Polarization.WeightOnePolarization H) (x : Complexification U)
    (hx : x ∈ H.antiholomorphic) (hn : x ≠ 0) : weightOnePolarizedMetric P x < 0 := by
  let y := coefficientConjugation U x
  have hy : y ∈ H.holomorphic := (H.conjugate_mem _).mp (by simpa [y] using hx)
  have hyn : y ≠ 0 := fun h => hn (by simpa [y] using congrArg (coefficientConjugation U) h)
  have hp := P.hodge_positive y hy hyn
  rw [show coefficientConjugation U y = x from coefficientConjugation_involutive U x,
    rationalAlternating_baseChange_skew P.form P.alternating y x,mul_neg,Complex.neg_re,neg_pos] at hp
  exact hp

/-- Projecting to the holomorphic part of a character is injective on
every subspace with positive polarization metric. -/
theorem finrank_le_holomorphic_of_positive_character {H : WeightOneHodgeStructure U}
    (P : CM.Polarization.WeightOnePolarization H) (T : End ℚ U) (hT : IsHodgeMap H H T) (z : ℂ)
    (W : Submodule ℂ (Complexification U)) (hW : W ≤ weightOneCharacter T z)
    (hPos : ∀ x ∈ W, x ≠ 0 → 0 < weightOnePolarizedMetric P x) :
    finrank ℂ W ≤ finrank ℂ (H.holomorphic ⊓ weightOneCharacter T z : Submodule ℂ (Complexification U)) := by
  let : FiniteDimensional ℚ U := H.finiteDimensional
  let f := (H.holomorphic.projectionOnto H.antiholomorphic H.complementary).comp W.subtype
  let Q := H.holomorphic ⊓ weightOneCharacter T z
  have hfQ (x : W) : (f x).val ∈ Q := by
    have h := character_hodge_split H T hT z
    obtain ⟨u,hu,v,hv,hEq⟩ := Submodule.mem_sup.mp (h.symm ▸ hW x.property)
    let π := H.holomorphic.projectionOnto H.antiholomorphic H.complementary
    have he : π x.val = ⟨u,hu.1⟩ := by
      rw [← hEq,map_add,Submodule.projectionOnto_apply_of_mem_left _ hu.1,
        Submodule.projectionOnto_apply_of_mem_right _ hv.1,add_zero]
    change (π x.val).val ∈ Q
    rw [he]
    exact hu
  let F : W →ₗ[ℂ] Q :=
    { toFun := fun x => ⟨(f x).val,hfQ x⟩
      map_add' := fun x y => Subtype.ext (congrArg (fun z : H.holomorphic => z.val) (map_add f x y))
      map_smul' := fun a x => Subtype.ext (congrArg (fun z : H.holomorphic => z.val) (map_smul f a x)) }
  have hFi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    suffices he : x = 0 by rw [he]; exact Submodule.zero_mem _
    by_contra hn
    have hfx : f x = 0 := Subtype.ext (congrArg (fun z : Q => z.val) (show F x = 0 from hx))
    have hxQ : x.val ∈ H.antiholomorphic :=
      (Submodule.projectionOnto_apply_eq_zero_iff H.complementary).mp hfx
    have hx₀ : x.val ≠ 0 := fun he => hn (Subtype.ext he)
    exact (not_lt_of_gt (weightOnePolarizedMetric_negative P x.val hxQ hx₀))
      (hPos x.val x.property hx₀)
  exact LinearMap.finrank_le_finrank_of_injective hFi

#print axioms finrank_le_holomorphic_of_positive_character

end

end Mumford
