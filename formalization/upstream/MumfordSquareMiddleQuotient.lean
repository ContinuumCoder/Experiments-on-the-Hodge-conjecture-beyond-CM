import MumfordUpstream.MumfordSquareMiddleDivisors

/-! The quotient by divisor products in actual middle Betti cohomology. -/

namespace Mumford.MumfordSquare

open Module OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.ActualDivisorSquare Mumford.GeometricCorrespondences
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- The exceptional quotient of middle rational Hodge classes on a square. -/
abbrev squareMiddleExceptionalQuotient (A : AbelianVariety) :=
  (squareMiddleHodgeClasses A) ⧸ (squareMiddleDivisorProducts A)

/-- Descent of membership in the middle Künneth summand. -/
theorem mem_nativeMiddle_of_tmul_mem {K : Type*} [Field K] [Algebra ℚ K]
    (A : AbelianVariety) (u : (square A).rationalCohomology 4)
    (hu : (1 : K) ⊗ₜ[ℚ] u ∈ ((nativeSquareExternal22 A).baseChange K).range) :
    u ∈ (nativeSquareExternal22 A).range := by
  have hfix : (nativeSquareProjector22 A).baseChange K ((1 : K) ⊗ₜ[ℚ] u) = (1 : K) ⊗ₜ[ℚ] u := by
    obtain ⟨v, hv⟩ := hu
    rw [← hv]
    exact nativeSquareProjector22_external_baseChange K A v
  have hf : Function.Injective (TensorProduct.mk ℚ K ((square A).rationalCohomology 4) 1) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx =>
      (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ ((square A).rationalCohomology 4) x).mp hx)
  have h : nativeSquareProjector22 A u = u := by
    apply hf
    change (1 : K) ⊗ₜ[ℚ] nativeSquareProjector22 A u = (1 : K) ⊗ₜ[ℚ] u
    rwa [← LinearMap.baseChange_tmul]
  exact ⟨nativeSquareKunneth22 A u, h⟩

/-- The two independent middle Hodge classes form a basis of the full
exceptional quotient once the native middle Hodge and divisor bounds hold. -/
theorem squareMiddle_quotient_basis (A : AbelianVariety)
    (hH : Module.finrank ℚ (squareMiddleHodgeClasses A) ≤ 4)
    (hD : 2 ≤ Module.finrank ℚ (squareMiddleDivisorProducts A))
    (z : Fin 2 → squareMiddleHodgeClasses A)
    (hz : LinearIndependent ℚ (fun j => (squareDivisorProducts A).mkQ (z j).val)) :
    ∃ basis : Basis (Fin 2) ℚ (squareMiddleExceptionalQuotient A),
      ∀ j, basis j = (squareMiddleDivisorProducts A).mkQ (z j) := by
  let U := squareMiddleHodgeClasses A
  let D := squareMiddleDivisorProducts A
  let P := squareDivisorProducts A
  let : FiniteDimensional ℚ ((square A).rationalCohomology 4) :=
    Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness.integralProjective_cohomology_finite (square A) 4
  let f := P.mkQ.comp U.subtype
  have hker : D ≤ LinearMap.ker f := by
    intro x hx
    change P.mkQ x.val = 0
    exact (Submodule.Quotient.mk_eq_zero (p := P)).mpr hx
  let fQ := D.liftQ f hker
  let w : Fin 2 → squareMiddleExceptionalQuotient A := fun j => D.mkQ (z j)
  have hw : LinearIndependent ℚ w := by
    apply LinearIndependent.of_comp fQ
    simpa [w, fQ, f, Function.comp_def] using hz
  have hlo : 2 ≤ Module.finrank ℚ (U ⧸ D) := by
    simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank
  have heq : Module.finrank ℚ (U ⧸ D) = 2 := by
    have h : Module.finrank ℚ (U ⧸ D) + Module.finrank ℚ D = Module.finrank ℚ U :=
      D.finrank_quotient_add_finrank
    change Module.finrank ℚ U ≤ 4 at hH
    change 2 ≤ Module.finrank ℚ D at hD
    omega
  have hcard : Fintype.card (Fin 2) = Module.finrank ℚ (squareMiddleExceptionalQuotient A) := by
    simpa only [Fintype.card_fin] using heq.symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hw hcard, ?_⟩
  intro j
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hw hcard) j

#print axioms mem_nativeMiddle_of_tmul_mem
#print axioms squareMiddle_quotient_basis

end

end Mumford.MumfordSquare
