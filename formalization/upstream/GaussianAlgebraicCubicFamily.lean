import MumfordUpstream.GaussianAlgebraicCubicChart

/-! The native Gaussian map over the common square-root parameter line. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits Polynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.GaussianCubicInfinityChart
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option maxHeartbeats 380000

private abbrev A := ParameterUnitRing
private abbrev L := PuncturedSquareRootRing
private abbrev B (p : IncidenceIndex → ℂ) := WeierstrassOpenRing p
private abbrev T (p : IncidenceIndex → ℂ) := GaussianSqrtRing p

private def parameterSquare : ℂ[X] →ₐ[ℂ] A := Polynomial.aeval (puncturedParameterCoordinate ^ 2)

/-- The coefficient map from the square-root parameter line sends
\(\lambda\) to \(c^2=r^4\). -/
def squareRootParameterToCubic : Spec (.of L) ⟶ Spec (.of ℂ[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ Spec.map (CommRingCat.ofHom parameterSquare.toRingHom)

theorem gaussianSqrtChart_rootSquare (p : IncidenceIndex → ℂ) :
    gaussianSqrtChartToPuncturedRoot p ≫ squareRootParameterToCubic =
      Spec.map (CommRingCat.ofHom
        ((Polynomial.aeval ((algebraMap (B p) (T p) (weierstrassParameterUnit p : B p)) ^ 2) :
          ℂ[X] →ₐ[ℂ] T p).toRingHom)) := by
  let f := unitParameterAlgHom (weierstrassParameterUnit p)
  let b := (Algebra.algHom (B p) (B p) (T p)).restrictScalars ℂ
  let a₀ := CommRingCat.ofHom parameterSquare.toRingHom
  let a₁ := CommRingCat.ofHom f.toRingHom
  let a₂ := CommRingCat.ofHom b.toRingHom
  have h : gaussianSqrtChartToPuncturedRoot p ≫ Spec.map (CommRingCat.ofHom (algebraMap A L)) =
      Spec.map a₂ ≫ Spec.map a₁ :=
    (gaussianSqrtChart_isPullback p).w.symm
  have hb : b.comp (f.comp parameterSquare) =
      (Polynomial.aeval ((algebraMap (B p) (T p) (weierstrassParameterUnit p : B p)) ^ 2) :
        ℂ[X] →ₐ[ℂ] T p) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, parameterSquare, Polynomial.aeval_X, map_pow]
    have hc : f puncturedParameterCoordinate = weierstrassParameterUnit p := coordinate_pullback p
    rw [hc]
    rfl
  change (gaussianSqrtChartToPuncturedRoot p) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ Spec.map a₀ = _
  calc
    _ = (Spec.map a₂ ≫ Spec.map a₁) ≫ Spec.map a₀ := by rw [← Category.assoc, h]
    _ = Spec.map (a₀ ≫ (a₁ ≫ a₂)) :=
      congrArg (· ≫ Spec.map a₀) (Spec.map_comp a₁ a₂).symm |>.trans
        (Spec.map_comp a₀ (a₁ ≫ a₂)).symm
    _ = _ := congrArg (fun g : ℂ[X] →ₐ[ℂ] T p => Spec.map (CommRingCat.ofHom g.toRingHom)) hb

variable (p : IncidenceIndex → ℂ)

/-- Base change the actual affine patch of the cubic along
\(\lambda=r^4\). -/
abbrev baseChangedCubicChart :=
  pullback (algebraicCubicChartParameter p).left squareRootParameterToCubic

/-- The affine Gaussian chart maps to the actual cubic family after
both are placed over the same square-root parameter line. -/
def gaussianToBaseChangedCubicChart (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0) :
    (affineSchemeOver ℂ (T p)).left ⟶ baseChangedCubicChart p :=
  pullback.lift (gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet).left
    (gaussianSqrtChartToPuncturedRoot p) (by
      have h := congrArg Over.Hom.left (gaussianToAlgebraicCubicChart_over_square p hp h₀ h₁ hdet)
      exact h.trans (gaussianSqrtChart_rootSquare p).symm)

def gaussianWitnessToBaseChangedCubicChart :
    (affineSchemeOver ℂ (T (witnessPoint ℂ))).left ⟶ baseChangedCubicChart (witnessPoint ℂ) := by
  obtain ⟨h₀, h₁, hdet⟩ := witness_coefficients (K := ℂ)
  exact gaussianToBaseChangedCubicChart _ witnessPoint_injective h₀ h₁ hdet

#print axioms gaussianToBaseChangedCubicChart
#print axioms gaussianWitnessToBaseChangedCubicChart

end

end MumfordUpstream.GaussianCompactCubicChart
