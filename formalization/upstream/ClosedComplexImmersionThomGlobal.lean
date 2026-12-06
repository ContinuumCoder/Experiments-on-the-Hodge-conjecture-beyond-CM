import OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.AllDegreeSource
import OAI.AlgebraicGeometry.CycleClass.Thom.Scheme.ClosedImmersion
import OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

/-! Global Thom comparison for an actual closed complex immersion,
with the complex orientation chosen by its native Thom class. -/

namespace MumfordUpstream.ClosedComplexImmersionThomGlobal

open CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Thom.Closed.ComplexImmersion.Constructions
open OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.AllDegreeSource.Constructions.Construction
open OAI.AlgebraicTopology.Cohomology.Singular.Basic
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.Scheme.ClosedImmersion.Constructions
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Betti.AffineDimension.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev Q := ModuleCat.of ℚ ℚ

def closedComplexImmersionThomGlobalIso {V : ComplexManifold} {p : ℕ}
    (Z : ClosedComplexImmersion V p) (n : ℕ) :
    singularCohomology Q (TopCat.of Z.regularAnalyticSpace) n ≅
      relativeSingularCohomology Q (TopCat.of Z.regularAmbientSpace)
        (Z.regularThomComplementOpen : Set Z.regularAmbientSpace) (2*p+n) := by
  let A := Z.regularThomComplementOpen
  let R := relativeSingularCochains Q (TopCat.of Z.regularAmbientSpace) (A : Set Z.regularAmbientSpace)
  let a := Classical.choose (cochainClass_surjective R (2*p) Z.regularThomClass)
  have ha := Classical.choose_spec (cochainClass_surjective R (2*p) Z.regularThomClass)
  let U : Opens Z.regularAmbientSpace := ⊤
  let e := regularSourceThomAllDegreeRelativeIso Z a ha U n
  let S := singularCohomologyPresheafTopIso Q (TopCat.of Z.regularAnalyticSpace) n
  let T := relativeCohomologyPresheafTopIso Q (TopCat.of Z.regularAmbientSpace) (A : Set Z.regularAmbientSpace) (2*p+n)
  exact S.symm ≪≫ e ≪≫ T

def schemeClosedImmersionThomIso {X Y : Over ProjectiveSpace.complexBase}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    [MetrizableSpace (schemeComplexPoints Y)] (i : X ⟶ Y) [IsClosedImmersion i.left]
    (p n : ℕ) (hp : functionFieldDifferentialDimension X.hom + p = functionFieldDifferentialDimension Y.hom) :
    singularCohomology Q (TopCat.of (schemeComplexPoints X)) n ≅
      relativeSingularCohomology Q (TopCat.of (schemeComplexPoints Y))
        (Set.range (schemeComplexPoints.map i))ᶜ (2*p+n) :=
  closedComplexImmersionThomGlobalIso (schemeClosedImmersion i p hp) n

#print axioms closedComplexImmersionThomGlobalIso
#print axioms schemeClosedImmersionThomIso

end
end MumfordUpstream.ClosedComplexImmersionThomGlobal
