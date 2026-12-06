import MumfordUpstream.AnalyticUnitBoundaryRemoval
import MumfordUpstream.AnalyticUnitOnZariskiOpen
import MumfordUpstream.AnalyticExteriorUnitSections

/-! Removing a unit boundary retains the analytic realization of the
original ordinary section on the closed divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.HolomorphicFreeModuleGenerators
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 3100000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y)

private abbrev N := RegularSmoothness.NativeModel X
private abbrev F := StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev J₀ {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev Ω := AnalytifiedForm.analyticHolomorphicFormModuleSheaf X

/-- The ordinary-section realization is the section image of the
algebraic unit under the native holomorphic exterior comparison. -/
def closedOrdinaryUnitReadout (q : ℕ) (A : X.left.Opens) (V : Opens (schemeComplexPoints X))
    (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen X A)
    (a : (exteriorModuleSheaf X q).val.obj (op A)) :=
  (SheafSections.holomorphicSheafSectionIso N (schemeComplexPoints X) V q).hom
    ((Analytification.Term.analytifiedExteriorHolomorphicIso X q).hom.val.app (op V)
      (analyticUnitOnZariskiOpen X A V hV a))

/-- Over the whole algebraic model this is the previously normalized
native exterior realization, restricted to the given analytic open. -/
theorem closedOrdinaryUnitReadout_top (q : ℕ) (V : Opens (schemeComplexPoints X))
    (a : (exteriorModuleSheaf X q).val.obj (op ⊤)) :
    closedOrdinaryUnitReadout (X := X) q ⊤ V (fun _ _ => trivial) a =
      (SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel X)
        (schemeComplexPoints X) V q).hom (nativeExteriorRealizationOn X V q a) := by
  let k := (SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel X)
    (schemeComplexPoints X) V q).hom
  change k ((Analytification.Term.analytifiedExteriorHolomorphicIso X q).hom.val.app (op V)
    (analyticUnitSectionOn X V a)) = k (nativeExteriorRealizationOn X V q a)
  exact congrArg k (analytifiedExteriorHolomorphicIso_apply_unitOn X V q a)

theorem analyticPushforwardEmptyBoundaryRemoval_apply_regularUnit {J : X.left.IdealSheafData}
    (hJ : J₀ J) (h : J = ⊤) (q : ℕ) (A : X.left.Opens) (V : Opens (schemeComplexPoints Y))
    (hV : preimageOpen f V ≤ Open.AffineIsoEvaluation.analyticOpen X A)
    (a : (exteriorModuleSheaf X q).val.obj (op A)) :
    (analyticPushforwardEmptyBoundaryRemoval f hJ h q).hom.hom.app (op V)
      (analyticUnitOnZariskiOpen X A (preimageOpen f V) hV
        ((regularToCartierLogModule X J.subschemeι q hJ).val.app (op A) a)) =
      closedOrdinaryUnitReadout q A (preimageOpen f V) hV a := by
  let s := op (preimageOpen f V)
  let r := regularToCartierLogModule X J.subschemeι q hJ
  let e := analyticEmptyBoundaryUnitIso (X := X) hJ h q
  let a₀ := analyticUnitOnZariskiOpen X A (preimageOpen f V) hV a
  let a₁ := analyticUnitOnZariskiOpen X A (preimageOpen f V) hV (r.val.app (op A) a)
  have t : e.hom.val.app s a₀ = a₁ := analyticUnitOnZariskiOpen_naturality X r A _ hV a
  have ht : e.inv.val.app s a₁ = a₀ := by
    rw [← t]
    have he := congrArg (fun m => m.val.app s) e.hom_inv_id
    exact ConcreteCategory.congr_hom he a₀
  let p := (Analytification.Term.analytifiedExteriorHolomorphicIso X q).hom.val.app s
  let k := (SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel X)
    (schemeComplexPoints X) (preimageOpen f V) q).hom
  change k (p (e.inv.val.app s a₁)) = k (p a₀)
  exact congrArg (fun u => k (p u)) ht

#print axioms analyticPushforwardEmptyBoundaryRemoval_apply_regularUnit
#print axioms closedOrdinaryUnitReadout_top

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
