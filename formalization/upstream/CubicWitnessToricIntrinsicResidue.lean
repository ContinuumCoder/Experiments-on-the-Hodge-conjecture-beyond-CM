import MumfordUpstream.CubicWitnessToricNormalDifferential
import Mumford.CubicNativePrincipalResidueExact
import Mumford.CubicWitnessNewtonStrictScheme
import Mumford.CubicEtaleKaehlerFrame

/-! The corrected cubic has a principal strict transform on the
Newton charts, and its residue takes values in the actual Kähler
forms of the strict-transform coordinate quotient. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory MvPolynomial KaehlerDifferential
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

private theorem etaleCoordinate_hasNormalFrame {σ A : Type*} [CommRing A] [Algebra ℂ A]
    (φ : MvPolynomial σ ℂ →+* A) (hEt : φ.Etale)
    (hScalar : ∀ r : ℂ, φ (C r) = algebraMap ℂ A r)
    (i : σ) (g : A) (hNormal : φ (X i) = g) :
    ∃ b : Module.Basis σ A Ω[A⁄ℂ], D ℂ A g = b i := by
  letI : Algebra (MvPolynomial σ ℂ) A := φ.toAlgebra
  letI : Algebra.Etale (MvPolynomial σ ℂ) A := hEt.toAlgebra
  letI : IsScalarTower ℂ (MvPolynomial σ ℂ) A :=
    IsScalarTower.of_algebraMap_eq (fun r => (hScalar r).symm)
  refine ⟨etalePolynomialKaehlerBasis (K := ℂ) (A := A) (σ := σ),?_⟩
  rw [etalePolynomialKaehlerBasis_apply]
  exact congrArg (D ℂ A) hNormal.symm

theorem etaleBoundaryCoordinates_nativeNormalFrame (y : Fin 5 → ℂ) (P : ChartPolynomials)
    (h : EtaleBoundaryCoordinates y P) :
    ∃ (i : Fin 5) (_ : y i ≠ 0)
      (f : DifferentialHypersurfaceNeighborhood.Construction.derivationNeighborhood (pderiv i) P)
      (n : ℕ) (b : Module.Basis (BoundaryChartIndices y n) (Localization.Away f) Ω[Localization.Away f⁄ℂ]),
      let A := Localization.Away f
      let g := algebraMap ChartPolynomials A P
      D ℂ A g = b (Sum.inr none) := by
  classical
  obtain ⟨i,hi,f,n,φ,η,hEt,hScalar,hNormal,hBoundary,hPoint⟩ := h
  let A := Localization.Away f
  let σ := BoundaryChartIndices y n
  let g := algebraMap ChartPolynomials A P
  obtain ⟨b,hG⟩ := etaleCoordinate_hasNormalFrame (σ := σ) (A := A) φ hEt hScalar (Sum.inr none) g hNormal
  exact ⟨i,hi,f,n,b,hG⟩

structure LocalStrictFrame (y : Fin 5 → ℂ) (P : ChartPolynomials) where
  i : Fin 5
  outside : y i ≠ 0
  f : DifferentialHypersurfaceNeighborhood.Construction.derivationNeighborhood (pderiv i) P
  n : ℕ
  frame : Module.Basis (BoundaryChartIndices y n) (Localization.Away f) Ω[Localization.Away f⁄ℂ]
  normal : D ℂ (Localization.Away f) (algebraMap ChartPolynomials (Localization.Away f) P) =
    frame (Sum.inr none)

theorem etaleBoundaryCoordinates_intrinsicResidue (y : Fin 5 → ℂ) (P : ChartPolynomials)
    (h : EtaleBoundaryCoordinates y P) : Nonempty (LocalStrictFrame y P) := by
  obtain ⟨i,hi,f,n,b,hG⟩ := etaleBoundaryCoordinates_nativeNormalFrame y P h
  exact ⟨⟨i,hi,f,n,b,hG⟩⟩

namespace LocalStrictFrame

variable {y : Fin 5 → ℂ} {P : ChartPolynomials} (c : LocalStrictFrame y P)

abbrev chartRing := Localization.Away c.f

abbrev strictEquation : c.chartRing := algebraMap ChartPolynomials c.chartRing P

abbrev strictRing := hypersurfaceRing c.strictEquation

def residue (q : ℕ) :
    (⋀[c.chartRing]^(q+1) Ω[c.chartRing⁄ℂ]) →ₗ[c.chartRing] (⋀[c.strictRing]^q Ω[c.strictRing⁄ℂ]) := by
  classical
  let σ := BoundaryChartIndices y c.n
  letI : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact hypersurfaceResidue c.frame (Sum.inr none) q c.strictEquation

theorem residue_of_representative (q : ℕ)
    (w : ⋀[c.chartRing]^(q+1) Ω[c.chartRing⁄ℂ]) (η : ⋀[c.chartRing]^q Ω[c.chartRing⁄ℂ])
    (h : logResidueRepresentative q c.strictEquation w η) :
    c.residue q w = coefficientExteriorMap ℂ c.chartRing c.strictRing q η := by
  classical
  let σ := BoundaryChartIndices y c.n
  letI : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact hypersurfaceResidue_of_representative c.frame (Sum.inr none) q c.strictEquation c.normal w η h

def logResidue (q : ℕ) :
    logNumeratorLattice (K := ℂ) (q+1) c.strictEquation →ₗ[c.chartRing]
      (⋀[c.strictRing]^q Ω[c.strictRing⁄ℂ]) :=
  (c.residue q).comp (logNumeratorLattice _ _).subtype

theorem logResidue_surjective (q : ℕ) : Function.Surjective (c.logResidue q) := by
  classical
  let σ := BoundaryChartIndices y c.n
  letI : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact hypersurfaceLogResidue_surjective c.frame (Sum.inr none) q c.strictEquation c.normal

theorem logResidue_exact (q : ℕ) :
    Function.Exact (hypersurfaceRegularNumerator (K := ℂ) q c.strictEquation) (c.logResidue q) := by
  classical
  let σ := BoundaryChartIndices y c.n
  letI : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact hypersurfaceLogResidue_exact c.frame (Sum.inr none) q c.strictEquation c.normal

end LocalStrictFrame

theorem witnessCorrectedEquation_toricStrictScheme (j : Fin 2) :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
      (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
        let F := witnessCorrectedEquation h₀ h₁ hA hdet j D
        ∀ a : Fin 29,
          Nonempty ((hypersurfaceOpenInAmbient (witnessNewtonPolynomialPullback a F)
            (chartExceptionalEquation a)).image ≅
           Spec (CommRingCat.of (hypersurfaceRing (strictPolynomial a F)))) := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := witness_complex_mem_configurationNewtonOpen
  obtain ⟨D,G,hD₀,hD,hG,hForm⟩ := actualFramedEquation_normalForm_on_open
    (witnessRows ℂ) 8 h₀ h₁ hA hdet hOpen j
  rw [witness_complex_checkedFace_eq h₀ h₁ hA hdet] at hForm
  let H := checkedFaceCoefficients ℂ
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero (checkedFaceCoefficients_certificate_ne_zero ℂ) j
  refine ⟨h₀,h₁,hA,hdet,D,hD₀,hD,?_⟩
  dsimp only
  rw [witnessCorrectedEquation,hForm]
  intro a
  exact ⟨witnessNewtonStrictTransformIso (H.cubic j) (H.constant j) (H.quartic j) hκ hTests G hG a⟩

#print axioms etaleBoundaryCoordinates_intrinsicResidue
#print axioms LocalStrictFrame.residue_of_representative
#print axioms LocalStrictFrame.logResidue_surjective
#print axioms LocalStrictFrame.logResidue_exact
#print axioms witnessCorrectedEquation_toricStrictScheme

end
end MumfordUpstream.CubicAmbientTopology
