import MumfordUpstream.AlgebraicAffineLogResidue
import MumfordUpstream.CubicWitnessToricBoundary
import MumfordUpstream.CubicWitnessExceptionalPointEquation
import Mumford.CubicEtaleLogNumeratorLift
import Mumford.CubicPolynomialCrossingRegular

/-! The explicit étale Newton coordinates give the actual affine
logarithmic residue model at both corrected witness centers. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry MvPolynomial Module KaehlerDifferential
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private noncomputable def affineCrossingDataOfEtaleCoordinates {σ A : Type} [Fintype σ] [DecidableEq σ]
    [CommRing A] [Algebra ℂ A] (φ : MvPolynomial σ ℂ →+* A) (hEt : φ.Etale)
    (hScalar : ∀ r : ℂ, φ (C r) = algebraMap ℂ A r)
    (i : σ) (E : Finset σ) (hi : i ∉ E) : AffineCrossingData A σ := by
  letI : Algebra (MvPolynomial σ ℂ) A := φ.toAlgebra
  letI : Algebra.Etale (MvPolynomial σ ℂ) A := hEt.toAlgebra
  letI : IsScalarTower ℂ (MvPolynomial σ ℂ) A :=
    IsScalarTower.of_algebraMap_eq (fun r => (hScalar r).symm)
  refine {
    g := algebraMap (MvPolynomial σ ℂ) A (X i)
    t := algebraMap (MvPolynomial σ ℂ) A (∏ j ∈ E, X j)
    normalIndex := i
    frame := etalePolynomialKaehlerBasis
    normalDerivative := (etalePolynomialKaehlerBasis_apply i).symm
    normalRegular := flatPolynomial_normal_regular i
    boundaryRegular := flatPolynomial_product_regular E
    boundaryRegularOnStrict := flatPolynomial_product_regular_mod_normal i E hi
    normalRegularOnBoundary := flatPolynomial_normal_regular_mod_product i E hi
    numeratorLift := etaleLogNumeratorRestriction_surjective i E hi
    tangentFrame := ?_ }
  exact etaleNormalQuotientKaehlerBasis (K := ℂ) (A := A) i

private theorem affineCrossingData_of_boundaryCoordinates {A : Type} [CommRing A]
    [Algebra ℂ A] [Algebra ChartPolynomials A] (y : Fin 5 → ℂ) (P : ChartPolynomials)
    (E : Finset ↥(vanishingCoordinates y)) (n : ℕ)
    (φ : MvPolynomial (BoundaryChartIndices y n) ℂ →+* A) (hEt : φ.Etale)
    (hScalar : ∀ r : ℂ, φ (C r) = algebraMap ℂ A r)
    (hNormal : φ (X (Sum.inr none)) = algebraMap ChartPolynomials A P)
    (hBoundary : ∀ j : ↥(vanishingCoordinates y),
      φ (X (Sum.inr (some j))) = algebraMap ChartPolynomials A (X j.val)) :
    ∃ (c : AffineCrossingData A (BoundaryChartIndices y n)),
      c.g = algebraMap ChartPolynomials A P ∧ c.t = pointBoundaryEquation A y E ∧
        c.normalIndex = Sum.inr none := by
  classical
  let σ := BoundaryChartIndices y n
  let e : ↥(vanishingCoordinates y) ↪ σ :=
    ⟨fun j => Sum.inr (some j), fun _ _ h => Option.some.inj (Sum.inr.inj h)⟩
  let E' := E.map e
  have hn : (Sum.inr none : σ) ∉ E' := by
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    cases hj
  let c := affineCrossingDataOfEtaleCoordinates φ hEt hScalar (Sum.inr none) E' hn
  refine ⟨c,hNormal,?_,rfl⟩
  change φ (∏ j ∈ E', X j) = _
  rw [map_prod, show E' = E.map e from rfl, Finset.prod_map]
  exact Finset.prod_congr rfl (fun j _ => hBoundary j)

theorem etaleBoundaryCoordinates_affineCrossingData (y : Fin 5 → ℂ) (P : ChartPolynomials)
    (E : Finset ↥(vanishingCoordinates y)) (h : EtaleBoundaryCoordinates y P) :
    ∃ (i : Fin 5) (_ : y i ≠ 0)
      (f : DifferentialHypersurfaceNeighborhood.Construction.derivationNeighborhood (pderiv i) P) (n : ℕ)
      (c : AffineCrossingData (Localization.Away f) (BoundaryChartIndices y n)),
      c.g = algebraMap ChartPolynomials (Localization.Away f) P ∧
      c.t = pointBoundaryEquation (Localization.Away f) y E ∧ c.normalIndex = Sum.inr none := by
  obtain ⟨i,hi,f,n,φ,_,hEt,hScalar,hNormal,hBoundary,_⟩ := h
  exact ⟨i,hi,f,n,affineCrossingData_of_boundaryCoordinates y P E n φ hEt hScalar hNormal hBoundary⟩

/-- The principal localization carrying the residue frame still contains
the specified complex point. -/
theorem etaleBoundaryCoordinates_affineCrossingData_contains (y : Fin 5 → ℂ) (P : ChartPolynomials)
    (E : Finset ↥(vanishingCoordinates y)) (h : EtaleBoundaryCoordinates y P) :
    ∃ (i : Fin 5) (_ : y i ≠ 0)
      (f : DifferentialHypersurfaceNeighborhood.Construction.derivationNeighborhood (pderiv i) P) (n : ℕ)
      (c : AffineCrossingData (Localization.Away f) (BoundaryChartIndices y n))
      (η : Localization.Away f →+* (chartPointIdeal y).ResidueField),
      c.g = algebraMap ChartPolynomials (Localization.Away f) P ∧
      c.t = pointBoundaryEquation (Localization.Away f) y E ∧ c.normalIndex = Sum.inr none ∧
      ∀ p : ChartPolynomials, η (algebraMap ChartPolynomials (Localization.Away f) p) =
        algebraMap ChartPolynomials (chartPointIdeal y).ResidueField p := by
  obtain ⟨i,hi,f,n,φ,η,hEt,hScalar,hNormal,hBoundary,hη⟩ := h
  obtain ⟨c,hg,ht,hn⟩ := affineCrossingData_of_boundaryCoordinates y P E n φ hEt hScalar hNormal hBoundary
  exact ⟨i,hi,f,n,c,η,hg,ht,hn,hη⟩

/-- At every point of the strict transform over either center, the
chart residue model uses the actual normalized strict equation and
the exceptional components through that point. -/
theorem witnessCorrectedEquation_affineCrossingData (j : Fin 2) :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
      (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
      (D : Fin 4 → BranchPolynomial ℂ), D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
        let F := witnessCorrectedEquation h₀ h₁ hA hdet j D
        ∀ (a : Fin 29) (y : Fin 5 → ℂ),
          monomialMap a y = 0 → eval y (strictPolynomial a F) = 0 →
          ∃ (i : Fin 5) (_ : y i ≠ 0)
            (f : DifferentialHypersurfaceNeighborhood.Construction.derivationNeighborhood
              (pderiv i) (strictPolynomial a F)) (n : ℕ)
            (c : AffineCrossingData (Localization.Away f) (BoundaryChartIndices y n)),
            c.g = algebraMap ChartPolynomials (Localization.Away f) (strictPolynomial a F) ∧
            c.t = pointBoundaryEquation (Localization.Away f) y (exceptionalBoundaryThrough a y) ∧
            algebraMap ChartPolynomials (Localization.Away f) (chartExceptionalEquation a) =
              algebraMap ChartPolynomials (Localization.Away f) (exceptionalBoundaryAway a y) * c.t ∧
            c.normalIndex = Sum.inr none := by
  obtain ⟨h₀,h₁,hA,hdet,D,hD₀,hD,h⟩ := witnessCorrectedEquation_toricEtaleBoundary j
  refine ⟨h₀,h₁,hA,hdet,D,hD₀,hD,?_⟩
  dsimp only
  intro a y hy hP
  obtain ⟨i,hi,f,n,c,hg,ht,hn⟩ := etaleBoundaryCoordinates_affineCrossingData y _
    (exceptionalBoundaryThrough a y) ((h a y).2 hy hP)
  refine ⟨i,hi,f,n,c,hg,ht,?_,hn⟩
  rw [ht]
  exact chartExceptionalEquation_algebraMap_factor_through_point (Localization.Away f) a y

#print axioms etaleBoundaryCoordinates_affineCrossingData
#print axioms etaleBoundaryCoordinates_affineCrossingData_contains
#print axioms witnessCorrectedEquation_affineCrossingData

end
end MumfordUpstream.CubicAmbientTopology
