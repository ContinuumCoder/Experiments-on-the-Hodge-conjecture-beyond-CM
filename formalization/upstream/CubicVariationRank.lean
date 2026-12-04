import MumfordUpstream.CubicFamilyHodgeType
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A connected variation carries middle Hodge type from one fibre to
every fibre when the rank of its odd third filtration is locally constant. -/

namespace MumfordUpstream.CubicAmbientTopology

open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The rank of the odd Hodge subbundle is the only variation input to the
last step of this weight-four argument. -/
theorem cubicFamilyOdd_type22_of_locallyConstant_filtrationRank
    {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    (q : S → CubicPlaneParameter)
    (H : ∀ s, Pure (cubicFamilyIntersectionCohomology (q s) 4) 4)
    (F : ∀ s, ℤ → Submodule ℂ (ComplexCubicFamilyIH4 (q s)))
    (hF : ∀ s (p r : ℕ), 3 ≤ p → (H s).piece p r ≤ F s 3)
    (hDeck : ∀ s (p r : ℕ) {x}, x ∈ (H s).piece p r →
      cubicFamilyIH4ComplexSign (q s) x ∈ (H s).piece p r)
    (hFinite : ∀ s, FiniteDimensional ℂ ↥(F s 3 ⊓ cubicFamilyOddIH4 (q s)))
    (hLocal : IsLocallyConstant (fun s => Module.finrank ℂ ↥(F s 3 ⊓ cubicFamilyOddIH4 (q s))))
    (s₀ : S)
    (hZero : F s₀ 3 ⊓ cubicFamilyOddIH4 (q s₀) = ⊥) (s : S)
    (x : cubicFamilyIntersectionCohomology (q s) 4)
    (hx : cubicFamilyIH4Sign (q s) x = -x) : x ∈ (H s).hodgeClasses 2 := by
  let _ : FiniteDimensional ℂ ↥(F s 3 ⊓ cubicFamilyOddIH4 (q s)) := hFinite s
  let _ : FiniteDimensional ℂ ↥(F s₀ 3 ⊓ cubicFamilyOddIH4 (q s₀)) := hFinite s₀
  have hRank := hLocal.apply_eq_of_preconnectedSpace s s₀
  have hZeroRank : Module.finrank ℂ ↥(F s₀ 3 ⊓ cubicFamilyOddIH4 (q s₀)) = 0 :=
    Submodule.finrank_eq_zero.mpr hZero
  exact cubicFamilyOdd_rational_hodge_of_filtered_zero (q s) (H s) (F s) (hF s) (hDeck s)
    (Submodule.finrank_eq_zero.mp (hRank.trans hZeroRank)) x hx

#print axioms cubicFamilyOdd_type22_of_locallyConstant_filtrationRank

end
end MumfordUpstream.CubicAmbientTopology

