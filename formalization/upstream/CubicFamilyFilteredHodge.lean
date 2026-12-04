import MumfordUpstream.CubicFamilyHodgeType
import MumfordUpstream.CubicMovingFilteredPointJets

/-! For every certified moving cubic, the analytic point maps give the
manuscript's weight-four Hodge conclusion once the filtered localization
comparison is supplied on the intrinsic intersection cohomology. -/

namespace MumfordUpstream.CubicAmbientTopology

open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.PointDirectImage
open MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev E (c : CertifiedCubicPlaneParameter) (j : Fin 2) :=
  unframedMovingChartGerm c.val.rows c.val.2 j
private abbrev Enz (c : CertifiedCubicPlaneParameter) (j : Fin 2) :=
  unframedMovingChartGerm_ne_zero c.val.rows c.val.2 j
private abbrev N (c : CertifiedCubicPlaneParameter) (a : Fin 4 → Polynomial ℂ) (j : Fin 2) :=
  movingNumeratorGerm c.val.rows c.val.2 (a 0) (a 1) (a 2) (a 3) j
private abbrev D (c : CertifiedCubicPlaneParameter) (a : Fin 4 → Polynomial ℂ) (j : Fin 2)
    (h : N c a j ∈ originIdeal 5) :=
  movingDoublePole c.val.rows c.val.2 (a 0) (a 1) (a 2) (a 3) j h

/-- The remaining localized comparison is the injective assignment of
global double-pole numerators and the identification of its two point maps.
Under these hypotheses the third filtration of intrinsic odd IH is zero. -/
theorem cubicFamilyOddFiltration_eq_bot_of_filteredPointMaps (c : CertifiedCubicPlaneParameter)
    (F : ℤ → Submodule ℂ (ComplexCubicFamilyIH4 c.val))
    (num : (F 3 ⊓ cubicFamilyOddIH4 c.val : Submodule ℂ (ComplexCubicFamilyIH4 c.val)) →ₗ[ℂ]
      (Fin 4 → Polynomial ℂ)) (hinj : Function.Injective num)
    (H : Fin 2 → Type*) [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
    (G : ∀ j, ℤ → Submodule ℂ (H j)) (hG : ∀ j, Antitone (G j)) (h₅ : ∀ j, G j 5 = ⊥)
    [∀ j, FiniteDimensional ℂ (G j 4)] (h₄ : ∀ j, Module.finrank ℂ (G j 4) = 4)
    (φ : ∀ j, doublePoleSpace (E c j) →ₗ[ℂ] level (G j) 1) (hφ : ∀ j, Function.Surjective (φ j))
    (heq : ∀ j (r : OriginGerm 5) (a : originIdeal 5),
      levelOneDistribution (G j) (hG j) (h₅ j) (φ j (numeratorToDoublePole (Enz c j) (r • a))) =
        pointJetAction 5 r (levelOneDistribution (G j) (hG j) (h₅ j)
          (φ j (numeratorToDoublePole (Enz c j) a))))
    (hder : ∀ j (a : doublePoleSpace (E c j)),
      a.val = meromorphicDerivative (Fin.last 4) (germToMeromorphic (E c j))⁻¹ → φ j a = 0)
    (hbounded : ∀ x, globalDoublePoleTransition (num x 0) (num x 1) (num x 2) (num x 3) 0)
    (hvan : ∀ x j, N c (num x) j ∈ originIdeal 5)
    (hpoint : ∀ x j, φ j (D c (num x) j (hvan x j)) = 0) :
    F 3 ⊓ cubicFamilyOddIH4 c.val = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  let y : (F 3 ⊓ cubicFamilyOddIH4 c.val : Submodule ℂ (ComplexCubicFamilyIH4 c.val)) := ⟨x,hx⟩
  let a := num y
  have h (u v w : ℂ) : a 0 + Polynomial.C u * a 1 + Polynomial.C v * a 2 + Polynomial.C w * a 3 = 0 :=
    movingOddNumerator_eq_zero_of_filteredPointMaps c H G hG h₅ h₄ φ hφ heq hder
      (a 0) (a 1) (a 2) (a 3) (hbounded y) (hvan y) (hpoint y) u v w
  have h₀ : a 0 = 0 := by simpa using h 0 0 0
  have h₁ : a 1 = 0 := by simpa [h₀] using h 1 0 0
  have h₂ : a 2 = 0 := by simpa [h₀] using h 0 1 0
  have h₃ : a 3 = 0 := by simpa [h₀] using h 0 0 1
  have ha : a = 0 := by
    funext j
    fin_cases j <;> assumption
  have hy : y = 0 := hinj (ha.trans num.map_zero.symm)
  exact congrArg Subtype.val hy

#print axioms cubicFamilyOddFiltration_eq_bot_of_filteredPointMaps

end

end MumfordUpstream.CubicAmbientTopology
