import MumfordUpstream.ActualExteriorSquare
import Mathlib.LinearAlgebra.Projection

/-! # The Hodge circle on actual abelian cohomology

The action is obtained from the two genuine degree-one Hodge subspaces.
The exterior comparison transports the fixedness of every rational
`(p,p)` class to the cohomology of the abelian variety.
-/

namespace Mumford.HodgeCircle

noncomputable section

open OAI.AlgebraicGeometry.ComplexMultiplication
open WeightOne.CM ExteriorBaseChange.CM ExteriorTypedBasis.CM
open Mumford.ExteriorSquare
open scoped TensorProduct

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

def weightOneAction (H : WeightOneHodgeStructure U) (z : ℂˣ) : Module.End ℂ (Complexification U) :=
  (z : ℂ) • H.holomorphic.projection H.antiholomorphic H.complementary +
    (↑z⁻¹ : ℂ) • H.antiholomorphic.projection H.holomorphic H.complementary.symm

theorem weightOneAction_of_type (H : WeightOneHodgeStructure U) (z : ℂˣ)
    (ε : Bool) (x : Complexification U) (hx : x ∈ H.signSubspace ε) :
    weightOneAction H z x = (↑(z ^ SignSwitch.CM.signValue ε) : ℂ) • x := by
  cases ε
  · change x ∈ H.antiholomorphic at hx
    simp only [weightOneAction, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.projection_apply_of_mem_right _ hx, Submodule.projection_apply_of_mem_left _ hx,
      smul_zero, zero_add, SignSwitch.CM.signValue, Bool.false_eq_true, ite_false, zpow_neg_one]
  · change x ∈ H.holomorphic at hx
    simp only [weightOneAction, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.projection_apply_of_mem_right _ hx, Submodule.projection_apply_of_mem_left _ hx,
      smul_zero, add_zero, SignSwitch.CM.signValue, ite_true, zpow_one]

private theorem weightOneAction_mul (H : WeightOneHodgeStructure U) (z w : ℂˣ) (x : Complexification U) :
    weightOneAction H z (weightOneAction H w x) = weightOneAction H (z * w) x := by
  have ht : x ∈ H.holomorphic ⊔ H.antiholomorphic := by
    rw [H.complementary.sup_eq_top]
    trivial
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp ht
  have act (ε : Bool) (y : Complexification U) (hy : y ∈ H.signSubspace ε) :
      weightOneAction H z (weightOneAction H w y) = weightOneAction H (z * w) y := by
    let j := SignSwitch.CM.signValue ε
    rw [weightOneAction_of_type H w ε y hy, map_smul, weightOneAction_of_type H z ε y hy,
      weightOneAction_of_type H (z * w) ε y hy, smul_smul, mul_zpow, Units.val_mul, mul_comm]
  rw [map_add, map_add, map_add, act true u hu, act false v hv]

private theorem weightOneAction_one (H : WeightOneHodgeStructure U) (x : Complexification U) :
    weightOneAction H 1 x = x := by
  simp only [weightOneAction, inv_one, Units.val_one, one_smul, LinearMap.add_apply]
  exact Submodule.projection_add_projection_eq_self H.complementary x

/-- The complexified Hodge circle acts by linear automorphisms in degree one. -/
def weightOneEquiv (H : WeightOneHodgeStructure U) (z : ℂˣ) :
    Complexification U ≃ₗ[ℂ] Complexification U where
  toLinearMap := weightOneAction H z
  invFun x := weightOneAction H z⁻¹ x
  left_inv x := by
    change weightOneAction H z⁻¹ (weightOneAction H z x) = x
    rw [weightOneAction_mul, inv_mul_cancel, weightOneAction_one]
  right_inv x := by
    change weightOneAction H z (weightOneAction H z⁻¹ x) = x
    rw [weightOneAction_mul, mul_inv_cancel, weightOneAction_one]

theorem wedge_weight (H : WeightOneHodgeStructure U) (z : ℂˣ) (n : ℕ)
    (ε : Fin n → Bool) (v : Fin n → Complexification U) (hv : ∀ i, v i ∈ H.signSubspace (ε i)) :
    exteriorPower.map n (weightOneAction H z) (exteriorPower.ιMulti ℂ n v) =
      (↑(z ^ (∑ i, SignSwitch.CM.signValue (ε i))) : ℂ) • exteriorPower.ιMulti ℂ n v := by
  rw [exteriorPower.map_apply_ιMulti]
  change exteriorPower.ιMulti ℂ n (fun i => weightOneAction H z (v i)) = _
  rw [show (fun i => weightOneAction H z (v i)) =
    (fun i => (↑(z ^ SignSwitch.CM.signValue (ε i)) : ℂ) • v i) from
      funext (fun i => weightOneAction_of_type H z (ε i) (v i) (hv i))]
  rw [AlternatingMap.map_smul_univ]
  have hprod (s : Finset (Fin n)) :
      (∏ i ∈ s, (↑(z ^ SignSwitch.CM.signValue (ε i)) : ℂ)) =
        (↑(z ^ (∑ i ∈ s, SignSwitch.CM.signValue (ε i))) : ℂ) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add, Units.val_mul, ih]
  rw [hprod Finset.univ]

def exteriorAction (H : WeightOneHodgeStructure U) (z : ℂˣ) (n : ℕ) :
    Module.End ℂ (Complexification (⋀[ℚ]^n U)) :=
  let := H.finiteDimensional
  let e := exteriorBaseChangeEquiv ℂ U n
  e.symm.toLinearMap.comp ((exteriorPower.map n (weightOneAction H z)).comp e.toLinearMap)

theorem exteriorAction_on_type (H : WeightOneHodgeStructure U) (z : ℂˣ) (p q : ℕ)
    (x : Complexification (⋀[ℚ]^(p + q) U)) (hx : x ∈ H.exteriorPureSubspace p q) :
    exteriorAction H z (p + q) x = (↑(z ^ ((p : ℤ) - q)) : ℂ) • x := by
  let := H.finiteDimensional
  let n := p + q
  let e := exteriorBaseChangeEquiv ℂ U n
  let f := exteriorPower.map n (weightOneAction H z)
  let c : ℂ := ↑(z ^ ((p : ℤ) - q))
  change x ∈ (exteriorSignedSpan H.signSubspace n ((p : ℤ) - q)).map e.symm.toLinearMap at hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  have hle : exteriorSignedSpan H.signSubspace n ((p : ℤ) - q) ≤ (f - c • LinearMap.id).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ε, v, hε, hv, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    simpa only [f, c, hε] using wedge_weight H z n ε v hv
  have hy' := LinearMap.mem_ker.mp (hle hy)
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hy'
  change e.symm (f (e (e.symm y))) = c • e.symm y
  rw [e.apply_symm_apply, hy', map_smul]

def onBetti {A : AbelianVariety} {H : HodgeOne A} (C : CupComparison A H) (z : ℂˣ) (n : ℕ) :
    Module.End ℂ (Complexification (A.variety.rationalCohomology n)) :=
  let e := (C.rational n).baseChange ℚ ℂ _ _
  e.toLinearMap.comp ((exteriorAction H z n).comp e.symm.toLinearMap)

/-- A rational Hodge class on an abelian variety is fixed by the
complexified Hodge circle acting through the actual exterior comparison. -/
theorem rationalHodgeClass_fixed {A : AbelianVariety} {H : HodgeOne A} (C : CupComparison A H)
    (z : ℂˣ) (p : ℕ) (a : A.variety.rationalCohomology (p + p)) (ha : A.variety.IsRationalHodgeClass p a) :
    onBetti C z (p + p) ((1 : ℂ) ⊗ₜ[ℚ] a) = (1 : ℂ) ⊗ₜ[ℚ] a := by
  have h := C.rational_hodge_preimage p a ha
  have hfix := exteriorAction_on_type H z p p _ h
  simp only [Int.sub_self, zpow_zero, Units.val_one, one_smul] at hfix
  change (C.rational (p + p)).baseChange ℚ ℂ _ _
    (exteriorAction H z (p + p) (((C.rational (p + p)).baseChange ℚ ℂ _ _).symm
      ((1 : ℂ) ⊗ₜ[ℚ] a))) = _
  rw [← LinearEquiv.baseChange_symm, LinearEquiv.baseChange_tmul, hfix,
    LinearEquiv.baseChange_tmul, LinearEquiv.apply_symm_apply]

#print axioms rationalHodgeClass_fixed

end

end Mumford.HodgeCircle
