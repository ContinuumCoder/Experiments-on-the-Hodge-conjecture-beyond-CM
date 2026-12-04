import Mumford.DistinctLabelExterior
import MumfordUpstream.HodgeCircle

/-! # The Hodge circle on the normalized exterior cube at a marked period -/

namespace Mumford.QuaternionHodgeStructure

open Module Mumford.HodgeCircle Mumford.DistinctLabelExterior
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open scoped TensorProduct

noncomputable section

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

/-- The two elliptic weight-one lines contribute the inverse of the two compact characters. -/
def normalizedExteriorCircle (H : WeightOneHodgeStructure U) (z : ℂˣ) (compact : Bool) :
    Module.End ℂ (⋀[ℂ]^3 (Complexification U)) :=
  ((↑(z ^ (2 * SignSwitch.CM.signValue (!compact))) : ℂ)) • exteriorPower.map 3 (weightOneAction H z)

/-- On written exterior tensors with three distinct labels, the actual normalized
circle has exactly the character of the active label. The total-weight shift by two
is the Tate twist, which is trivial on this circle. -/
theorem normalizedExteriorCircle_tprod (H : WeightOneHodgeStructure U) (z : ℂˣ) (compact active : Bool)
    (b : Basis (Fin 6) ℂ (Complexification U)) (v : ∀ i, labelSubspace b i)
    (hActive : (v 0 : Complexification U) ∈ H.signSubspace active)
    (h₁ : (v 1 : Complexification U) ∈ H.signSubspace compact)
    (h₂ : (v 2 : Complexification U) ∈ H.signSubspace compact) :
    normalizedExteriorCircle H z compact (tensorToDistinctLabels b (PiTensorProduct.tprod ℂ v)) =
      (↑(z ^ SignSwitch.CM.signValue active) : ℂ) •
        (tensorToDistinctLabels b (PiTensorProduct.tprod ℂ v) : ⋀[ℂ]^3 (Complexification U)) := by
  let ε : Fin 3 → Bool := ![active, compact, compact]
  have hv (i : Fin 3) : (v i : Complexification U) ∈ H.signSubspace (ε i) := by
    fin_cases i
    · exact hActive
    · exact h₁
    · exact h₂
  have hsum : 2 * SignSwitch.CM.signValue (!compact) + ∑ i, SignSwitch.CM.signValue (ε i) =
      SignSwitch.CM.signValue active := by
    cases compact <;> cases active <;> norm_num [ε, Fin.sum_univ_three, SignSwitch.CM.signValue]
  rw [tensorToDistinctLabels_tprod, normalizedExteriorCircle, LinearMap.smul_apply,
    wedge_weight H z 3 ε _ hv, smul_smul, ← Units.val_mul, ← zpow_add, hsum]

/-- Reordering the selected cubic embeddings multiplies their wedge by the sign of the permutation. -/
theorem selectedExteriorOrder_sign {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : Fin 3 → V) (π : Equiv.Perm (Fin 3)) :
    exteriorPower.ιMulti K 3 (v ∘ π) = Equiv.Perm.sign π • exteriorPower.ιMulti K 3 v :=
  (exteriorPower.ιMulti K 3).map_perm v π

#print axioms normalizedExteriorCircle_tprod
#print axioms selectedExteriorOrder_sign

end

end Mumford.QuaternionHodgeStructure
