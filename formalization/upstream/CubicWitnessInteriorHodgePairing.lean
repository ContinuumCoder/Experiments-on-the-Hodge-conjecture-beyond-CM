import MumfordUpstream.CubicWitnessInteriorPoincare
import MumfordUpstream.CurveCupHodge
import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition

/-! On the actual projective strict divisor, noncomplementary Hodge types
are orthogonal for the normalized middle Poincaré pairing. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicProjectiveTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CupPurity.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.Analysis.HodgeTheory.Decomposition.Definitions
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private theorem cup_hodgePiece_eq_zero_of_noncomplementary
    (Y : IntegralProjectiveVariety) (n m : ℕ) (hd : n + m = 2 * Y.complexDimension)
    (i : Bidegree n) (j : Bidegree m)
    (hij : i.val.1 + j.val.1 ≠ i.val.2 + j.val.2)
    (a : Y.complexCohomology n) (b : Y.complexCohomology m)
    (ha : a ∈ hodgePiece Y.presentation n i) (hb : b ∈ hodgePiece Y.presentation m j) :
    singularCohomologyCup (R := ℂ)
      (OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace Y.toOver) n m a b = 0 := by
  have ha₀ := (hodgePiece_mem_iff_native Y n i a).mp ha
  have hb₀ := (hodgePiece_mem_iff_native Y m j b).mp hb
  obtain ⟨⟨p,q⟩,hpq⟩ := i
  obtain ⟨⟨r,s⟩,hrs⟩ := j
  change p + q = n at hpq
  change r + s = m at hrs
  subst n
  subst m
  exact pure_top_cup_eq_zero Y p q r s hd hij a b ha₀ hb₀

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD))

private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD hS

/-- Orthogonality for all noncomplementary bidegrees in the fourth
cohomology of the strict transform, with the native Hodge spaces and
the same Poincaré pairing used for its interior quotient. -/
theorem witnessStrictMiddlePairing_hodgePiece_orthogonal
    (i j : Bidegree 4) (hij : i.val.1 + j.val.1 ≠ i.val.2 + j.val.2)
    (a b : ℂ ⊗[ℚ] (V h₀ h₁ hA hdet D hD hS).rationalCohomology 4)
    (ha : singularCohomologyComplexification _ 4 a ∈
      hodgePiece (V h₀ h₁ hA hdet D hD hS).presentation 4 i)
    (hb : singularCohomologyComplexification _ 4 b ∈
      hodgePiece (V h₀ h₁ hA hdet D hD hS).presentation 4 j) :
    LinearMap.BilinForm.baseChange ℂ (witnessStrictMiddlePairing h₀ h₁ hA hdet D hD hS) a b = 0 := by
  let Y := V h₀ h₁ hA hdet D hD hS
  let X := OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace Y.toOver
  have hd : 4 + 4 = 2 * Y.complexDimension := by rw [witnessStrictProjectiveVariety_complexDimension]
  have hPair : witnessStrictMiddlePairing h₀ h₁ hA hdet D hD hS = Mumford.Betti.pairingLinear Y 4 4 hd := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change Mumford.Betti.pairing Y 4 4 hd v u = Mumford.Betti.pairing Y 4 4 hd u v
    have h := Mumford.Betti.pairing_middle_graded_comm Y 4 hd v u
    norm_num at h
    exact h
  rw [hPair]
  apply Mumford.Betti.pairingLinear_baseChange_eq_zero_of_middleCup_eq_zero Y 4 hd
  exact cup_hodgePiece_eq_zero_of_noncomplementary Y 4 4 hd i j hij
    (singularCohomologyComplexification X 4 a) (singularCohomologyComplexification X 4 b) ha hb

#print axioms witnessStrictMiddlePairing_hodgePiece_orthogonal

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
