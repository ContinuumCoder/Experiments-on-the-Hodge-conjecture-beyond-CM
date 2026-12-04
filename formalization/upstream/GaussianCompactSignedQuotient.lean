import MumfordUpstream.GaussianOpenBettiInjective

/-! The proper pushforward yields an actual compact quotient class
whose restriction has the required sign. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.GaussianWeierstrassScheme MumfordUpstream.GaussianAuxiliaryCurves
open MumfordUpstream.GaussianWeierstrassPointQuotient
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev S (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (OrderedAffineRing p)
private abbrev T (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (WeierstrassOpenRing p)
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :=
  Functor.singularCohomologyPullback Q f n
private abbrev points {X Y : CS} (f : X ⟶ Y) := schemeComplexPointsFunctor.map f

private theorem pull_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a : H Z n) :
    pull f n (pull g n a) = pull (f ≫ g) n a :=
  (ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q f g n) a).symm

theorem compactGaussianLift_quotient_restriction_odd
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {D W : Variety}
    (f : D.toOver ⟶ W.toOver) (u : S p ⟶ D.toOver) (v : T p ⟶ W.toOver)
    [IsOpenImmersion u.left] [IsOpenImmersion v.left]
    (hF : IsPullback (gaussianWeierstrassOpenMap p).left u.left v.left f.left)
    (hpF : IsProper f.left)
    (hη : f.left (genericPoint D.carrier) = genericPoint W.carrier)
    (hdeg : f.left.residueDegree (genericPoint D.carrier) = 1536)
    (n m : ℕ) (hnD : n + m = 2 * D.complexDimension) (hnW : n + m = 2 * W.complexDimension)
    (a : D.rationalCohomology n)
    (ha : ∀ g : OrderedRotations, pull (TopCat.ofHom (gaussianRotation p g)) n (pull (points u) n a) =
      pull (points u) n a)
    (hOdd : pull (gaussianOrderedSign p) n (pull (points u) n a) = -pull (points u) n a) :
    let β := (1536 : ℚ)⁻¹ • pushforward f n n m hnD hnW a
    pull (points (gaussianWeierstrassOddOpen p)) n (pull (points v) n β) =
      -pull (points v) n β := by
  intro β
  have hC : u ≫ f = gaussianWeierstrassOpenMap p ≫ v :=
    Over.OverMorphism.ext hF.w.symm
  have he : pull (gaussianWeierstrassTopMap p) n (pull (points v) n β) =
      pull (points u) n (pullback f n β) := by
    change pull (points (gaussianWeierstrassOpenMap p)) n (pull (points v) n β) =
      pull (points u) n (pull (points f) n β)
    rw [pull_comp, pull_comp, ← schemeComplexPointsFunctor.map_comp, ← schemeComplexPointsFunctor.map_comp, hC]
  have hβ := compactGaussianLift_of_invariant p hp f u v hF hpF hη hdeg n m hnD hnW a ha
  change pull (points u) n (pullback f n β) = pull (points u) n a at hβ
  apply gaussianWeierstrass_odd_of_orderedPullback_odd p hp n _
  rwa [he, hβ]

#print axioms compactGaussianLift_quotient_restriction_odd

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
