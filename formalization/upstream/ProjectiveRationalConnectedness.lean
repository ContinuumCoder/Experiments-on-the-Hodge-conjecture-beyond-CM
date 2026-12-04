import MumfordUpstream.CyclicPeriodReciprocalParameter
import MumfordUpstream.GeometricConiveau
import Mumford.DoubleSolidScheme

/-! The classical geometric results used on the two rational parameter
lines of the Gaussian fivefold. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Cubic Mumford.DoubleSolid
open Mumford.CubicPlaneConfiguration Mumford.Coniveau
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev L := compactPeriodParameterLine

/-- A rational curve connects any two complex points of a nonempty
Zariski open of an integral projective variety. -/
def RationallyConnected (X : Variety) : Prop :=
  ∃ U : X.carrier.Opens, U ≠ ⊥ ∧
    ∀ x y : schemeComplexPoints X.toOver,
      schemeComplexPoints.underlying x ∈ U → schemeComplexPoints.underlying y ∈ U →
      ∃ f : L ⟶ X.toOver, finiteParameterPoint 0 ≫ f = x ∧ reciprocalParameterPoint 0 ≫ f = y

def CommonNonemptyOpen (X Y : CS) : Prop :=
  ∃ U : CS, Nonempty U.left ∧
    ∃ i : U ⟶ X, ∃ j : U ⟶ Y, IsOpenImmersion i.left ∧ IsOpenImmersion j.left

/-- Campana and Kollár–Miyaoka–Mori, applied to the double cover of
projective three-space given by the canonical bundle formula. -/
def SmoothQuarticDoubleSolidIsRationallyConnected : Prop :=
  ∀ (F : MvPolynomial (Fin 4) ℂ) (_hF : F.IsHomogeneous 4)
    (a : ℂ) (_ha : a ≠ 0)
    (_hSmooth : ∀ i, Algebra.Smooth ℂ (HypersurfaceAlgebra (chartEquation i F a)))
    (i : Fin 4) (X : Variety),
    CommonNonemptyOpen X.toOver (affineSchemeOver ℂ (HypersurfaceAlgebra (chartEquation i F a))) →
    RationallyConnected X

/-- The fibration corollary of Graber–Harris–Starr, for a smooth
projective total space over the projective line. -/
def RationalConnectivityOverProjectiveLine : Prop :=
  ∀ (X : Variety) (f : X.toOver ⟶ L), IsDominant f.left →
    (∃ bad : Set ℂ, bad.Finite ∧ ∀ t ∉ bad,
      ∃ Y : Variety, RationallyConnected Y ∧
        Nonempty (Y.carrier ≅ pullback f.left (finiteParameterPoint t).left)) →
    RationallyConnected X

/-- The degree-three coniveau consequence of Bloch–Srinivas. -/
def RationalConnectivityConiveauThree : Prop :=
  ∀ X : Variety, RationallyConnected X → geometricConiveau X 1 3 = ⊤

/-- A fixed nonzero (c) in the Gaussian family gives smooth double
solids for all but finitely many values of the elliptic parameter. -/
theorem gaussianFixedPencil_cofinite_rationallyConnected
    (fano : SmoothQuarticDoubleSolidIsRationallyConnected)
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c : ℂ) (hc : c ≠ 0) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ s ∉ bad, ∀ (i : Fin 4) (X : Variety),
      CommonNonemptyOpen X.toOver (affineSchemeOver ℂ
        (HypersurfaceAlgebra (chartEquation i (branchQuarticPencil p (c ^ 2 * s) (s-1))
          (c * s * (s-1))))) → RationallyConnected X := by
  obtain ⟨bad,hfin,hC⟩ := fixedCover_cofinite_allCharts_smooth p hp 2 hc
  refine ⟨bad,hfin,fun s hs i X hOpen => ?_⟩
  obtain ⟨hs₀,hs₁,hSmooth⟩ := hC s hs
  have hn : c * s * (s-1) ≠ 0 := mul_ne_zero (mul_ne_zero hc hs₀) (sub_ne_zero.mpr hs₁)
  exact fano _ (branchQuartic_isHomogeneous p (c^2*s) (s-1)) _ hn (hSmooth _ hn) i X hOpen

#print axioms gaussianFixedPencil_cofinite_rationallyConnected

end
end Mumford.Betti
