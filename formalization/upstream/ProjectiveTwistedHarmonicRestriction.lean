import MumfordUpstream.ProjectiveTwistedPullback
import OAI.AlgebraicTopology.DeRham.Comparison.ProjectiveNaturality

/-! Harmonic forms pull back to twisted-exact forms whenever their
actual Betti class vanishes on the smooth projective source. -/

namespace MumfordUpstream.ProjectiveClosedRotationCodifferential

open CategoryTheory
open OAI
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Component
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.Analysis.DifferentialForms.Manifold
open OAI.Analysis.HodgeTheory.Decomposition.ComponentRotation.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentLaplacian.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicTypes.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicClasses.Constructions
open scoped ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1200
set_option maxHeartbeats 2900000

variable {X Y : SmoothProjectivePresentation} (f : X.toOver ⟶ Y.toOver)

def componentClosedPullback (n : ℕ) : Y.componentClosedForms n →ₗ[ℂ] X.componentClosedForms n :=
  ((componentSmoothPullback f n).comp (Y.componentClosedForms n).subtype).codRestrict _
    (fun a => by
      change X.componentExteriorDerivative n (componentSmoothPullback f n a.val) = 0
      rw [← componentSmoothPullback_d, show Y.componentExteriorDerivative n a.val = 0 from a.property,
        map_zero])

private theorem complexSchemeBettiMap_comp {P Q R : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
    (u : P ⟶ Q) (v : Q ⟶ R) (n : ℕ) :
    schemeBettiMap (ModuleCat.of ℂ ℂ) n (u ≫ v) =
      schemeBettiMap (ModuleCat.of ℂ ℂ) n v ≫ schemeBettiMap (ModuleCat.of ℂ ℂ) n u := by
  unfold schemeBettiMap
  rw [Functor.map_comp, OAI.AlgebraicTopology.Cohomology.Singular.Functor.singularCohomologyPullback_comp]

theorem componentClosedPullback_Betti_class (n : ℕ) (a : Y.componentClosedForms n) :
    X.closedFormBettiClass n (componentClosedPullback f n a) =
      schemeBettiMap (ModuleCat.of ℂ ℂ) n f (Y.closedFormBettiClass n a) := by
  apply (X.componentBettiEquiv (ModuleCat.of ℂ ℂ) n).injective
  funext i
  let j := imageComponent f i
  let φ := componentMorphism f i
  have hFact : φ ≫ Y.componentInclusionOver j = X.componentInclusionOver i ≫ f :=
    componentMorphism_fac f i
  rw [X.componentBettiEquiv_closedFormBettiClass, X.componentBettiEquiv_apply]
  have hMap := congrArg (schemeBettiMap (ModuleCat.of ℂ ℂ) n) hFact
  rw [complexSchemeBettiMap_comp, complexSchemeBettiMap_comp] at hMap
  rw [← ConcreteCategory.comp_apply, ← hMap, ConcreteCategory.comp_apply,
    ← Y.componentBettiEquiv_apply, Y.componentBettiEquiv_closedFormBettiClass]
  have hComp := ConcreteCategory.congr_hom
    (IntegralProjectiveVariety.deRhamBettiIso_naturality φ n)
    ((Y.componentVariety j).deRhamClass n (Y.componentClosedFormsEquiv n a j))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.deRhamPullback_closedFormClass]
    at hComp
  exact hComp.symm

section
variable (Y)
  [∀ c : irreducibleComponents Y.carrier, MeasurableSpace (Y.componentVariety c).analyticSpace]
  [∀ c : irreducibleComponents Y.carrier, BorelSpace (Y.componentVariety c).analyticSpace]

theorem harmonicForm_twistedClosed (n : ℕ) (a : ComponentHarmonics Y n) :
    componentTwistedDerivative Y (n+1) a.val = 0 := by
  have dA : Y.componentExteriorDerivative (n+1) a.val = 0 := componentHarmonics_closed Y n a
  have hR : componentPositiveLaplacian Y n (componentRotation Y (n+1) a.val) = 0 := by
    rw [← componentPositiveLaplacian_rotation, show componentPositiveLaplacian Y n a.val = 0 from a.property, map_zero]
  let b : ComponentHarmonics Y n := ⟨componentRotation Y (n+1) a.val,hR⟩
  have dR : Y.componentExteriorDerivative (n+1) (componentRotation Y (n+1) a.val) = 0 :=
    componentHarmonics_closed Y n b
  change componentRotation Y (n+1+1) (Y.componentExteriorDerivative (n+1) a.val) -
    Y.componentExteriorDerivative (n+1) (componentRotation Y (n+1) a.val) = 0
  rw [dA,dR,map_zero,sub_zero]
end

variable
  [∀ c : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety c).analyticSpace]
  [∀ c : irreducibleComponents X.carrier, BorelSpace (X.componentVariety c).analyticSpace]
  [∀ c : irreducibleComponents Y.carrier, MeasurableSpace (Y.componentVariety c).analyticSpace]
  [∀ c : irreducibleComponents Y.carrier, BorelSpace (Y.componentVariety c).analyticSpace]

theorem harmonicRestriction_exists_ddc (n : ℕ) (a : ComponentHarmonics Y (n+1))
    (ha : schemeBettiMap (ModuleCat.of ℂ ℂ) (n+1+1) f
      (componentHarmonicBettiClass Y (n+1) a) = 0) :
    ∃ u : X.componentForms n,
      X.componentExteriorDerivative (n+1) (componentTwistedDerivative X n u) =
        componentSmoothPullback f (n+1+1) a.val := by
  let b := componentClosedPullback f (n+1+1) (componentHarmonicToClosed Y (n+1) a)
  have hBetti : X.closedFormBettiClass (n+1+1) b = 0 := by
    dsimp only [b]
    rw [componentClosedPullback_Betti_class]
    exact ha
  have hTwist : componentTwistedDerivative X (n+1+1) b.val = 0 := by
    change componentTwistedDerivative X (n+1+1) (componentSmoothPullback f (n+1+1) a.val) = 0
    rw [← componentSmoothPullback_twistedDifferential, harmonicForm_twistedClosed Y (n+1) a, map_zero]
  exact exists_ddcPrimitive X n b hBetti hTwist

#print axioms componentClosedPullback_Betti_class
#print axioms harmonicRestriction_exists_ddc

end
end MumfordUpstream.ProjectiveClosedRotationCodifferential
