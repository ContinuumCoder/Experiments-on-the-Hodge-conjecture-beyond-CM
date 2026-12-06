import MumfordUpstream.CubicWitnessRegularResidueCoefficient
import MumfordUpstream.AnalyticCartierOrdinaryInclusion

/-! Analytic pushforward of a logarithmic coefficient whose divisor is
empty is the pushforward of the ordinary holomorphic coefficient. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom]

private abbrev F (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification Z
private abbrev M (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Z)
private abbrev P (f : X ⟶ Y) := ModulePushforwardSquare.analyticHolomorphicModulePushforward f
private abbrev P₀ (f : X ⟶ Y) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (schemeComplexPointsFunctor.map f)
private abbrev InvertibleIdeal (J : X.left.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)

theorem regularToEmptyBoundaryLogModule_isIso {J : X.left.IdealSheafData}
    (hJ : InvertibleIdeal J) (h : J = ⊤) (n : ℕ) :
    IsIso (regularToCartierLogModule X J.subschemeι n hJ) := by
  subst J
  exact MumfordUpstream.CubicWitnessFiniteAffineAmbient.regularToCartierLogModule_unit_isIso X n hJ

def analyticEmptyBoundaryUnitIso {J : X.left.IdealSheafData} (hJ : InvertibleIdeal J) (h : J = ⊤) (n : ℕ) :
    (F X).obj (exteriorModuleSheaf X n) ≅ (F X).obj (cartierLogModule X J.subschemeι n hJ) :=
  (F X).mapIso (@asIso _ _ _ _ (regularToCartierLogModule X J.subschemeι n hJ)
    (regularToEmptyBoundaryLogModule_isIso hJ h n))

/-- Unit removal before forgetting the action of holomorphic functions. -/
abbrev analyticPushforwardEmptyBoundaryModuleRemoval (f : X ⟶ Y) {J : X.left.IdealSheafData}
    (hJ : InvertibleIdeal J) (h : J = ⊤) (n : ℕ) :
    (P f).obj ((F X).obj (cartierLogModule X J.subschemeι n hJ)) ≅
      (P f).obj (AnalytifiedForm.analyticHolomorphicFormModuleSheaf X n) :=
  (P f).mapIso (analyticEmptyBoundaryUnitIso hJ h n).symm ≪≫
    (P f).mapIso (Analytification.Term.analytifiedExteriorHolomorphicIso X n)

/-- Remove the unit Cartier equation on the closed target, then read
the result in the actual holomorphic cochain complex. -/
def analyticPushforwardEmptyBoundaryRemoval (f : X ⟶ Y) {J : X.left.IdealSheafData}
    (hJ : InvertibleIdeal J) (h : J = ⊤) (n : ℕ) :
    (M Y).obj ((P f).obj ((F X).obj (cartierLogModule X J.subschemeι n hJ))) ≅
      (P₀ f).obj ((analyticOrdinaryHolomorphicCochains X).X n) :=
  (M Y).mapIso (analyticPushforwardEmptyBoundaryModuleRemoval f hJ h n) ≪≫
    (P₀ f).mapIso (ModuleForget.holomorphicModuleSheafForgetIso (RegularSmoothness.NativeModel X)
      (schemeComplexPoints X) n)

#print axioms analyticPushforwardEmptyBoundaryRemoval
#print axioms analyticPushforwardEmptyBoundaryModuleRemoval

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
