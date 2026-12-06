import MumfordUpstream.HodgeCircle

/-! # Intertwiners for the actual weight-one Hodge circle -/

namespace Mumford.HodgeCircle

open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM

noncomputable section

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

/-- A circle element with distinct characters detects each actual Hodge type. -/
theorem mem_signSubspace_of_weightOneAction (H : WeightOneHodgeStructure U) (z : ℂˣ)
    (hz : (z : ℂ) ≠ (↑z⁻¹ : ℂ)) (ε : Bool) (x : Complexification U)
    (hx : weightOneAction H z x = (↑(z ^ SignSwitch.CM.signValue ε) : ℂ) • x) :
    x ∈ H.signSubspace ε := by
  have hcomp : x ∈ H.holomorphic ⊔ H.antiholomorphic := by
    rw [H.complementary.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hcomp
  rw [map_add, weightOneAction_of_type H z true u hu, weightOneAction_of_type H z false v hv] at hx
  cases ε
  · simp only [SignSwitch.CM.signValue, Bool.false_eq_true, ite_false, ite_true, zpow_neg_one, zpow_one, smul_add] at hx
    have hc : ((z : ℂ) - (↑z⁻¹ : ℂ)) • u = 0 := by
      rw [sub_smul, add_right_cancel hx, sub_self]
    have hu₀ := (smul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hz)
    change u + v ∈ H.antiholomorphic
    simpa only [hu₀, zero_add] using hv
  · simp only [SignSwitch.CM.signValue, Bool.false_eq_true, ite_false, ite_true, zpow_neg_one, zpow_one, smul_add] at hx
    have hc : ((z : ℂ) - (↑z⁻¹ : ℂ)) • v = 0 := by
      rw [sub_smul, add_left_cancel hx, sub_self]
    have hv₀ := (smul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hz)
    change u + v ∈ H.holomorphic
    simpa only [hv₀, add_zero] using hu

/-- Intertwining one separating circle element makes a rational linear map a Hodge map. -/
theorem map_signSubspace_of_intertwine (HU : WeightOneHodgeStructure U) (HV : WeightOneHodgeStructure V)
    (z : ℂˣ) (hz : (z : ℂ) ≠ (↑z⁻¹ : ℂ)) (f : U →ₗ[ℚ] V)
    (hf : ∀ x, weightOneAction HV z (f.baseChange ℂ x) = f.baseChange ℂ (weightOneAction HU z x))
    (ε : Bool) (x : Complexification U) (hx : x ∈ HU.signSubspace ε) :
    f.baseChange ℂ x ∈ HV.signSubspace ε := by
  apply mem_signSubspace_of_weightOneAction HV z hz
  rw [hf, weightOneAction_of_type HU z ε x hx, map_smul]

#print axioms mem_signSubspace_of_weightOneAction
#print axioms map_signSubspace_of_intertwine

end

end Mumford.HodgeCircle
