import MumfordUpstream.CubicWitnessToricBoundary
import Mumford.CubicNativeStrictSaturation
import OAI.AlgebraicGeometry.Resolution.Blowups.Smooth.TransformedCoordinateHypersurface

/-! The pointed coordinate system at the Newton exceptional fibre
supplies a smooth affine strict divisor over the complex numbers. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Resolution.Blowups
open Smooth.TransformedCoordinateHypersurface.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem coordinateQuotient_smooth {σ B : Type} [Finite σ] [CommRing B] [Algebra ℂ B]
    (φ : MvPolynomial σ ℂ →+* B) (hEt : φ.Etale)
    (hScalar : ∀ c : ℂ, φ (C c) = algebraMap ℂ B c)
    (i : σ) (a : B) (ha : φ (X i) = a) : Algebra.Smooth ℂ (hypersurfaceRing a) := by
  let A := MvPolynomial σ ℂ
  let : Algebra A B := φ.toAlgebra
  let : Algebra.Etale A B := hEt.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun c => (hScalar c).symm)
  let I : Ideal A := Ideal.span {X i}
  let : Algebra.Smooth ℂ (A ⧸ I) := coordinateHyperplane_smooth i
  have hI : I.map (algebraMap A B) = Ideal.span {a} := by
    rw [show I = Ideal.span {X i} from rfl, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun p : B => Ideal.span {p}) ha
  let : Algebra.Smooth ℂ (B ⧸ I.map (algebraMap A B)) :=
    smooth_etale_extended_quotient (k := ℂ) (B := B) I
  exact Algebra.Smooth.of_equiv (Ideal.quotientEquivAlgOfEq ℂ hI)

theorem etaleBoundaryCoordinates_strictQuotient_smooth
    (y : Fin 5 → ℂ) (P : ChartPolynomials) (h : EtaleBoundaryCoordinates y P) :
    ∃ (i : Fin 5) (_ : y i ≠ 0)
      (r : DifferentialHypersurfaceNeighborhood.Construction.derivationNeighborhood (pderiv i) P)
      (η : Localization.Away r →+* (chartPointIdeal y).ResidueField),
      (∀ p : ChartPolynomials,
        η (algebraMap ChartPolynomials (Localization.Away r) p) = algebraMap ChartPolynomials _ p) ∧
      Algebra.Smooth ℂ (hypersurfaceRing (algebraMap ChartPolynomials (Localization.Away r) P)) := by
  classical
  obtain ⟨i,hi,r,n,φ,η,hEt,hScalar,hP,_,hPoint⟩ := h
  let σ := Fin n ⊕ Option ↥(vanishingCoordinates y)
  let B := Localization.Away r
  exact ⟨i,hi,r,η,hPoint,coordinateQuotient_smooth (σ := σ) (B := B) φ hEt hScalar
    (Sum.inr none) (algebraMap ChartPolynomials B P) hP⟩

#print axioms etaleBoundaryCoordinates_strictQuotient_smooth

end

end MumfordUpstream.CubicAmbientTopology
