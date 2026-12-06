import MumfordUpstream.GeometricFibreMonodromy
import MumfordUpstream.GaussianAnalyticCompactFibre

/-! Deligne's global invariant cycle theorem in degree three, on the
actual smooth open of the projective family. Monodromy is the native
Betti continuation of the restricted family. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.CurveDerivedPushforward Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open Mumford.DeligneIntersectionComplex Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream.RationalLocalSystemMonodromy MumfordUpstream.RationalDirectImageOpenBaseChange
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

local instance invariantCyclesDerived (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev B := compactPeriodParameterLine
private abbrev top := schemeComplexPointsFunctor.obj

/-- On a smooth open of a projective family, the invariant degree-three
classes are restrictions of classes on the smooth projective total space. -/
def ProjectiveGlobalInvariantDegreeThree : Prop :=
  ∀ (X : Variety) (f : X.toOver ⟶ B) (U : B.left.Opens) (V : Opens (top B)),
    V = schemeAnalyticOpen B U → Smooth (f.left ∣_ U) →
    let F := schemeComplexPointsFunctor.map f
    let W := (Opens.map F).obj V
    let Y := (Opens.toTopCat (top X.toOver)).obj W
    let S := (Opens.toTopCat (top B)).obj V
    let p := restrictedMap F V
    ∀ [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]
      [LocallyPathConnectedSpace S] (I : InjectiveResolution (constantRationalSheaf Y))
      (hL : HasLocalGermBasis ((DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 3).obj
        (directImageConstant p))) (s : S)
      (v : directImageStalk p 3 s),
      (∀ γ : Path.Homotopic.Quotient s s,
        (pathTransport _ hL).along γ v = v) →
      ∃ z : X.rationalCohomology 3,
        PB (fiberInclusion p s ≫ W.inclusion') 3 z = derivedStalkToFiberBetti p I 3 s v

end

end Mumford.Betti
