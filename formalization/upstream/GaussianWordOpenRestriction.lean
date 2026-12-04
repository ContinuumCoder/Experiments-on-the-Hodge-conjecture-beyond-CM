import MumfordUpstream.GaussianWordTraceInvariance
import MumfordUpstream.GaussianNativeCurveProduct
import MumfordUpstream.GaussianCompactInvariantTrace

/-! Restriction of the compact Gaussian invariants to the branch-free
chart used by the normalized trace. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open CategoryTheory
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianWeierstrassPointQuotient
open MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :=
  Functor.singularCohomologyPullback Q f n

theorem gaussianNativeAffineOpen_eq_compactBettiOpen (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) :
    gaussianNativeAffineOpen p hp = gaussianCompactBettiOpen p hp := by
  rfl

private theorem pull_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a : H Z n) :
    pull f n (pull g n a) = pull (f ≫ g) n a :=
  (ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q f g n) a).symm

/-- Compact invariance passes to the exact pullback appearing in the
normalized trace as soon as the scheme action agrees on the open. -/
theorem compactGaussianWord_fixed_on_open (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (d : ∀ i, End (gaussianEllipticFactor i).toOver)
    (g : OrderedRotations) (a : (gaussianCompactBettiProduct p hp).rationalCohomology 5)
    (hfixed : pullback (gaussianCompactWordAction p hp d g) 5 a = a)
    (hcompat : ∀ x : gaussianOrderedTop p,
      schemeComplexPoints.map (gaussianCompactBettiOpen p hp) (gaussianRotation p g x) =
        schemeComplexPoints.map (gaussianCompactWordAction p hp d g)
          (schemeComplexPoints.map (gaussianCompactBettiOpen p hp) x)) :
    pull (TopCat.ofHom (gaussianRotation p g)) 5
      (pull (schemeComplexPointsFunctor.map (gaussianCompactBettiOpen p hp)) 5 a) =
        pull (schemeComplexPointsFunctor.map (gaussianCompactBettiOpen p hp)) 5 a := by
  let r := TopCat.ofHom (gaussianRotation p g)
  let j := schemeComplexPointsFunctor.map (gaussianCompactBettiOpen p hp)
  let s := schemeComplexPointsFunctor.map (gaussianCompactWordAction p hp d g)
  have h : r ≫ j = j ≫ s := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    exact hcompat
  change pull r 5 (pull j 5 a) = pull j 5 a
  rw [pull_comp, h, ← pull_comp]
  exact congrArg (pull j 5) hfixed

#print axioms gaussianNativeAffineOpen_eq_compactBettiOpen
#print axioms compactGaussianWord_fixed_on_open

end
end MumfordUpstream.GaussianAuxiliaryCurves
