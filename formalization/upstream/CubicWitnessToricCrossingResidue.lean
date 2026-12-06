import MumfordUpstream.CubicWitnessToricIntrinsicResidue
import MumfordUpstream.CubicWitnessExceptionalPointEquation
import Mumford.CubicLogNormalCrossingResidue
import Mumford.CubicEtaleLogNumeratorLift
import Mumford.CubicPolynomialCrossingRegular

/-! The logarithmic residue along the corrected cubic strict transform
keeps the actual Newton boundary in the source and in the target. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory MvPolynomial KaehlerDifferential
open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true

structure LocalCrossingFrame (y : Fin 5 → ℂ) (P : ChartPolynomials)
    (E : Finset ↥(vanishingCoordinates y)) extends LocalStrictFrame y P where
  normalRegular : IsRegular toLocalStrictFrame.strictEquation
  boundaryRegular : IsRegular (pointBoundaryEquation toLocalStrictFrame.chartRing y E)
  boundaryRegularOnStrict : IsRegular (algebraMap toLocalStrictFrame.chartRing toLocalStrictFrame.strictRing
    (pointBoundaryEquation toLocalStrictFrame.chartRing y E))
  normalRegularOnBoundary : IsRegular (algebraMap toLocalStrictFrame.chartRing
    (hypersurfaceRing (pointBoundaryEquation toLocalStrictFrame.chartRing y E)) toLocalStrictFrame.strictEquation)
  boundaryLift : ∀ q, Function.Surjective (logNumeratorRestriction (K := ℂ) (A := toLocalStrictFrame.chartRing)
    (B := toLocalStrictFrame.strictRing) q (pointBoundaryEquation toLocalStrictFrame.chartRing y E))
  tangentFrame : Module.Basis (TangentVariables
    (Sum.inr none : BoundaryChartIndices y toLocalStrictFrame.n)) toLocalStrictFrame.strictRing
      Ω[toLocalStrictFrame.strictRing⁄ℂ]

private theorem etaleCoordinates_crossing_properties {σ A : Type*} [CommRing A] [Algebra ℂ A]
    (φ : MvPolynomial σ ℂ →+* A) (hEt : φ.Etale)
    (hScalar : ∀ r : ℂ, φ (C r) = algebraMap ℂ A r)
    (i : σ) (E : Finset σ) (hi : i ∉ E) (g t : A)
    (hG : φ (X i) = g) (hT : φ (∏ j ∈ E, X j) = t) :
    (∃ b : Module.Basis σ A Ω[A⁄ℂ], D ℂ A g = b i) ∧
      IsRegular g ∧ IsRegular t ∧ IsRegular (algebraMap A (hypersurfaceRing g) t) ∧
      IsRegular (algebraMap A (hypersurfaceRing t) g) ∧
      (∀ q, Function.Surjective (logNumeratorRestriction (K := ℂ) (B := hypersurfaceRing g) q t)) ∧
      Nonempty (Module.Basis (TangentVariables i) (hypersurfaceRing g) Ω[hypersurfaceRing g⁄ℂ]) := by
  letI : Algebra (MvPolynomial σ ℂ) A := φ.toAlgebra
  letI : Algebra.Etale (MvPolynomial σ ℂ) A := hEt.toAlgebra
  letI : IsScalarTower ℂ (MvPolynomial σ ℂ) A :=
    IsScalarTower.of_algebraMap_eq (fun r => (hScalar r).symm)
  change algebraMap (MvPolynomial σ ℂ) A (X i) = g at hG
  change algebraMap (MvPolynomial σ ℂ) A (∏ j ∈ E, X j) = t at hT
  subst g t
  exact ⟨⟨etalePolynomialKaehlerBasis, (etalePolynomialKaehlerBasis_apply i).symm⟩,
    flatPolynomial_normal_regular i,flatPolynomial_product_regular E,flatPolynomial_product_regular_mod_normal i E hi,
    flatPolynomial_normal_regular_mod_product i E hi,fun q => etaleLogNumeratorRestriction_surjective i E hi q,
    ⟨etaleNormalQuotientKaehlerBasis i⟩⟩

theorem etaleBoundaryCoordinates_crossingFrame (y : Fin 5 → ℂ) (P : ChartPolynomials)
    (E₀ : Finset ↥(vanishingCoordinates y)) (h : EtaleBoundaryCoordinates y P) :
    Nonempty (LocalCrossingFrame y P E₀) := by
  classical
  obtain ⟨i,hi,f,n,φ,η,hEt,hScalar,hNormal,hBoundary,hPoint⟩ := h
  let A := Localization.Away f
  let σ := BoundaryChartIndices y n
  let jMap : ↥(vanishingCoordinates y) ↪ σ :=
    ⟨fun j => Sum.inr (some j),fun _ _ h => Option.some.inj (Sum.inr.inj h)⟩
  let E := E₀.map jMap
  have hMem : (Sum.inr none : σ) ∉ E := by
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    cases hj
  have hT : φ (∏ j ∈ E, X j) = pointBoundaryEquation A y E₀ := by
    rw [map_prod,show E = E₀.map jMap from rfl,Finset.prod_map]
    apply Finset.prod_congr rfl
    intro j _
    exact hBoundary j
  let g := algebraMap ChartPolynomials A P
  obtain ⟨⟨b,hb⟩,hg,ht₀,ht,hg',hLift,⟨b'⟩⟩ := etaleCoordinates_crossing_properties
    (σ := σ) (A := A) φ hEt hScalar (Sum.inr none) E hMem g (pointBoundaryEquation A y E₀) hNormal hT
  exact ⟨⟨⟨i,hi,f,n,b,hb⟩,hg,ht₀,ht,hg',hLift,b'⟩⟩

namespace LocalCrossingFrame

variable {y : Fin 5 → ℂ} {P : ChartPolynomials} {E : Finset ↥(vanishingCoordinates y)}
  (c : LocalCrossingFrame y P E)

abbrev R := c.toLocalStrictFrame.chartRing
abbrev S := c.toLocalStrictFrame.strictRing
abbrev g := c.toLocalStrictFrame.strictEquation
abbrev t := pointBoundaryEquation c.R y E

def inclusion (q : ℕ) :
    logNumeratorLattice (K := ℂ) (q+1) c.t →ₗ[c.R] logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t) := by
  classical
  letI : LinearOrder (BoundaryChartIndices y c.toLocalStrictFrame.n) := linearOrderOfSTO WellOrderingRel
  exact crossingRegularNumerator c.toLocalStrictFrame.frame q c.g c.t
    c.boundaryRegularOnStrict c.normalRegularOnBoundary

def residue (q : ℕ) :
    logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t) →ₗ[c.R]
      logNumeratorLattice (K := ℂ) q (algebraMap c.R c.S c.t) := by
  classical
  letI : LinearOrder (BoundaryChartIndices y c.toLocalStrictFrame.n) := linearOrderOfSTO WellOrderingRel
  exact crossingLogResidue c.toLocalStrictFrame.frame (Sum.inr none) q c.g c.t c.toLocalStrictFrame.normal
    c.boundaryRegularOnStrict c.normalRegularOnBoundary

theorem residue_shortExact (q : ℕ) :
    Function.Injective (c.inclusion q) ∧ Function.Exact (c.inclusion q) (c.residue q) ∧
      Function.Surjective (c.residue q) := by
  classical
  letI : LinearOrder (BoundaryChartIndices y c.toLocalStrictFrame.n) := linearOrderOfSTO WellOrderingRel
  refine ⟨crossingRegularNumerator_injective _ _ _ _ _ _ c.normalRegular, ?_, ?_⟩
  · exact crossingLogResidue_exact _ _ _ _ _ c.toLocalStrictFrame.normal _ _
  · exact crossingLogResidue_surjective_of_numeratorLift _ _ _ _ _ c.toLocalStrictFrame.normal _ _ (c.boundaryLift q)

end LocalCrossingFrame

#print axioms etaleBoundaryCoordinates_crossingFrame
#print axioms LocalCrossingFrame.residue_shortExact

end
end MumfordUpstream.CubicAmbientTopology
