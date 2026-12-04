import MumfordUpstream.GaussianEllipticCompanionMaps
import MumfordUpstream.CyclicPeriodIntersectionCup
import MumfordUpstream.CyclicPeriodPositiveBranchRotation
import MumfordUpstream.NormalizedCurveWordEvaluation

/-! The nondegenerate pairing on the normalized words, using the actual
Gaussian covering curve and the two elliptic factors of the construction. -/

namespace Mumford.QuaternionHodgeStructure

open CategoryTheory Module Mumford.Betti Mumford.Cubic Mumford.CyclicPeriodField Mumford.QuaternionTriple
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianAuxiliaryCurves
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology
open WeightOne.CM

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private abbrev b := CoverType.gaussian
private abbrev K := PrimitiveDeckField b
private abbrev hK := primitiveDeckField_finrank b

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

private abbrev σ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev Aux (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

omit [NumberField.IsCMField K] in
theorem gaussian_companionRoot_of_orientation
    (m : MarkedPeriod E) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (hOrient : ∀ e : Emb E, m.orient e = true ↔
      e (algebraMap K E (primitiveDeckRoot b)) = (positivePrimitiveDeckRoot b)⁻¹)
    (hPositive : ∀ i, m.orient ((τ i).restrictScalars ℚ) = true) :
    σ (primitiveDeckRoot b) = -Complex.I := by
  have hz : positivePrimitiveDeckRoot b = Complex.I := positivePrimitiveDeckRoot_gaussian
  have h := (hOrient ((τ 0).restrictScalars ℚ)).mp (hPositive 0)
  change τ 0 (algebraMap K E (primitiveDeckRoot b)) = _ at h
  rw [(τ 0).commutes,hz,Complex.inv_I] at h
  exact h

/-- A calibrated comparison on the native compact cover determines all
sixteen dual pairs on the product with the original Gaussian elliptic
curves. The two elliptic maps are constructed with the specified CM
companion as common target. -/
theorem gaussian_auxiliary_dual_curve_pairing_of_companionData
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (m : MarkedPeriod E) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (B : CMKnownResults.CM.HodgeRealization (Aux m))
    (R : CMKnownResults.CM.HodgeRealization (Mumford.QuadraticCompanion.chosenType hK σ).hodgeStructure)
    (q : GaussianEllipticCompanionData σ R)
    (f : (compactPeriodVariety b p hp).toOver ⟶ B.abelianVariety.toOver)
    (s : ℚ) (hs : s ≠ 0)
    (hf : ∀ u v, compactPeriodRationalCup b p hp
      (pullback f 1 (B.comparison u)) (pullback f 1 (B.comparison v)) =
        s * m.auxiliaryTracePolarization.form u v) :
    let X := compactPeriodVariety b p hp
    let L := auxiliaryCurveFactors X gaussianEllipticFactor
    let g := auxiliaryCurveMaps m B R X gaussianEllipticFactor f q.map
    ∃ hL : ∀ i, (L i).complexDimension = 1,
      ∃ d : Bool × Word → ℂ, (∀ i, d i ≠ 0) ∧ ∀ (i j : Bool × Word),
        LinearMap.BilinForm.baseChange ℂ (pairingLinear (productOfCurves L) 5 5
            (by rw [productOfCurves_complexDimension L hL]))
          (pulledProjectedWord m B R L g τ (!i.1,i.2)) (pulledProjectedWord m B R L g τ j) =
          if i = j then d i else 0 := by
  dsimp only
  let X := compactPeriodVariety b p hp
  let Y := gaussianEllipticFactor
  have hX : X.complexDimension = 1 := compactPeriod_complexDimension b p hp
  have hY (i : Fin 2) : (Y i).complexDimension = 1 := by
    fin_cases i
    · exact compactAuxiliary_complexDimension .E₀
    · exact compactAuxiliary_complexDimension .E_g
  have hR : R.abelianVariety.variety.complexDimension = 1 := by
    have h := R.comparison.finrank_eq
    rw [hK,abelian_h1_finrank] at h
    omega
  refine exists_dual_pairing_of_auxiliary_curve_maps m B R τ hK hE
    X Y hX hY hR f q.map s hs ?_ q.proper q.dominates q.positiveDegree
  intro u v
  rw [← pairingLinear_apply,← compactPeriodRationalCup_eq_pairing]
  exact hf u v

theorem exists_gaussian_auxiliary_dual_curve_pairing
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (m : MarkedPeriod E) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (B : CMKnownResults.CM.HodgeRealization (Aux m))
    (R : CMKnownResults.CM.HodgeRealization (Mumford.QuadraticCompanion.chosenType hK σ).hodgeStructure)
    (hσ : σ (primitiveDeckRoot b) = -Complex.I)
    (f : (compactPeriodVariety b p hp).toOver ⟶ B.abelianVariety.toOver)
    (s : ℚ) (hs : s ≠ 0)
    (hf : ∀ u v, compactPeriodRationalCup b p hp
      (pullback f 1 (B.comparison u)) (pullback f 1 (B.comparison v)) =
        s * m.auxiliaryTracePolarization.form u v) :
    let X := compactPeriodVariety b p hp
    ∃ q : ∀ i, (gaussianEllipticFactor i).toOver ⟶ R.abelianVariety.toOver,
      let L := auxiliaryCurveFactors X gaussianEllipticFactor
      let g := auxiliaryCurveMaps m B R X gaussianEllipticFactor f q
      ∃ hL : ∀ i, (L i).complexDimension = 1,
        ∃ d : Bool × Word → ℂ, (∀ i, d i ≠ 0) ∧ ∀ (i j : Bool × Word),
          LinearMap.BilinForm.baseChange ℂ (pairingLinear (productOfCurves L) 5 5
              (by rw [productOfCurves_complexDimension L hL]))
            (pulledProjectedWord m B R L g τ (!i.1,i.2)) (pulledProjectedWord m B R L g τ j) =
            if i = j then d i else 0 := by
  obtain ⟨q⟩ := exists_gaussianEllipticCompanionData σ hσ R
  exact ⟨q.map, gaussian_auxiliary_dual_curve_pairing_of_companionData p hp m hE τ B R q f s hs hf⟩

#print axioms gaussian_auxiliary_dual_curve_pairing_of_companionData
#print axioms exists_gaussian_auxiliary_dual_curve_pairing

end

end Mumford.QuaternionHodgeStructure
