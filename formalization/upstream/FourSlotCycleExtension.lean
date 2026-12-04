import MumfordUpstream.CoefficientCycleExtension
import MumfordUpstream.FourSlotCoefficientEvaluation

/-! # The eight crossed classes descend after their complex calculation -/

namespace Mumford.MumfordSquare

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.ExternalCupKoszul (Betti)
open Mumford.AllPowersPairings Mumford.GeometricCorrespondences Mumford.MixedKunnethCoefficientCup
open Mumford.ActualDivisorSquare Mumford.BalancedInvariants Mumford.Contractions Mumford.ExteriorInvariants
open Mumford.ExteriorTensor (extendedH1)
open Mumford.ExteriorSquare (CupComparison FactorWord HodgeOne)
open Mumford.HodgeCircle (extendCoefficients extendCoefficients_tmul)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {K : Type*} [Field K] [Algebra ℚ K]

private theorem extendCoefficients_coefficientPair (k : K →ₐ[ℚ] ℂ) (X Y : Variety) (m n : ℕ)
    (x : K ⊗[ℚ] X.rationalCohomology m) (y : K ⊗[ℚ] Y.rationalCohomology n) :
    extendCoefficients k _ (coefficientPair K x y) =
      coefficientPair ℂ (extendCoefficients k _ x) (extendCoefficients k _ y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [coefficientPair_add_left, map_add, hx, hx']
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [coefficientPair_add_right, map_add, hy, hy']
    | tmul t y => simp only [coefficientPair_tmul K (X := X) (Y := Y),
        coefficientPair_tmul ℂ (X := X) (Y := Y), extendCoefficients_tmul, map_mul]

private theorem extendCoefficients_coefficientBettiCup (k : K →ₐ[ℚ] ℂ) (X : TopCat.{0}) (m n : ℕ)
    (x : K ⊗[ℚ] Betti X m) (y : K ⊗[ℚ] Betti X n) :
    extendCoefficients k _ (coefficientBettiCup K X m n x y) =
      coefficientBettiCup ℂ X m n (extendCoefficients k _ x) (extendCoefficients k _ y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t y => simp only [coefficientBettiCup_tmul, extendCoefficients_tmul, map_mul]

private theorem map_pairingMatrix (k : K →ₐ[ℚ] ℂ) (p : Profile) (x y : FourfoldWord) :
    k (pairingMatrix (k := K) (crossingPermutation p) x y) =
      pairingMatrix (k := ℂ) (crossingPermutation p) x y := by
  rw [pairingMatrix_eq_labelwisePairing, pairingMatrix_eq_labelwisePairing]
  simp only [Mumford.Contractions.labelwisePairing, Mumford.Contractions.permutationPairing, map_prod]
  apply Finset.prod_congr rfl
  intro l _
  apply Finset.prod_congr rfl
  intro j _
  generalize x l j = a
  generalize y l (crossingPermutation p l j) = b
  fin_cases a <;> fin_cases b <;> simp [standardVector, Mumford.Contractions.omega]

/-- Computing a crossed operator using the complex eigenspaces gives
the extension of the same crossed operator over the arithmetic field. -/
theorem squareOperatorComparison_crossed_extendCoefficients (k : K →ₐ[ℚ] ℂ) (A : AbelianVariety)
    {J : HodgeOne A} (C : CupComparison A J) {ι : Type*} [LinearOrder ι]
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A)) (d : Basis FactorWord ℂ (extendedH1 ℂ A))
    (hd : ∀ w, extendCoefficients k _ (b w) = d w) (p : Profile) :
    extendCoefficients k _
        (squareOperatorComparison K A C b₀ b (Contractions.extendCoefficients (crossedEndomorphism p))) =
      squareOperatorComparison ℂ A C b₀ d (Contractions.extendCoefficients (crossedEndomorphism p)) := by
  rw [squareOperatorComparison_crossed, squareOperatorComparison_crossed]
  simp only [fourSlotWordTensor, map_sum, map_smul, map_smulₛₗ]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  · exact map_pairingMatrix k p x y
  unfold squareExternal22OverField
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  change extendCoefficients k _ ((nativeSquareExternal22 A).baseChange K (coefficientPair K _ _)) =
    (nativeSquareExternal22 A).baseChange ℂ (coefficientPair ℂ _ _)
  rw [extendCoefficients_baseChange, extendCoefficients_coefficientPair k A.variety A.variety 2 2]
  have hc (w : FourfoldWord) : extendCoefficients k (A.variety.rationalCohomology 2)
      (coefficientBettiCup K (Betti.Scheme.schemePointSpace A.toOver) 1 1 (b fun l => w l 0) (b fun l => w l 1)) =
      coefficientBettiCup ℂ (Betti.Scheme.schemePointSpace A.toOver) 1 1 (d fun l => w l 0) (d fun l => w l 1) := by
    simpa only [hd] using extendCoefficients_coefficientBettiCup k (Betti.Scheme.schemePointSpace A.toOver) 1 1
      (b fun l => w l 0) (b fun l => w l 1)
  rw [hc x, hc y]

/-- The memberships required for the rational exceptional classes can
be verified using the marked complex degree-one words. -/
theorem crossed_class_of_complex_crossed_class (k : K →ₐ[ℚ] ℂ) (A : AbelianVariety)
    {J : HodgeOne A} (C : CupComparison A J) {ι : Type*} [LinearOrder ι]
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A)) (d : Basis FactorWord ℂ (extendedH1 ℂ A))
    (hd : ∀ w, extendCoefficients k _ (b w) = d w) (p : Profile)
    (h : squareOperatorComparison ℂ A C b₀ d (Contractions.extendCoefficients (crossedEndomorphism p)) ∈
      coefficientCycleClasses ℂ (square A) 2) (c : K) :
    c • squareOperatorComparison K A C b₀ b (Contractions.extendCoefficients (crossedEndomorphism p)) ∈
      coefficientCycleClasses K (square A) 2 := by
  apply (coefficientCycleClasses_iff_extendCoefficients k (square A) 2 _).mpr
  rw [map_smulₛₗ, squareOperatorComparison_crossed_extendCoefficients k A C b₀ b d hd p]
  exact (coefficientCycleClasses ℂ (square A) 2).smul_mem (k c) h

#print axioms squareOperatorComparison_crossed_extendCoefficients
#print axioms crossed_class_of_complex_crossed_class

end

end Mumford.MumfordSquare
