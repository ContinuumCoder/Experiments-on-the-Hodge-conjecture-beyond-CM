import MumfordUpstream.ClosedSNCFiniteBetti
import MumfordUpstream.ClosedSNCGlobalTotal
import MumfordUpstream.ProjectiveSmoothBettiRepresentatives

/-! The zero-column restriction of a global closed smooth form admits
a primitive in the actual SNC sheaf total whenever its Betti class
vanishes on every component of the boundary. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Component
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Integral
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open OAI.AlgebraicTopology.DeRham.Comparison.DoubleComplexAugmentation.DoubleComplex
open OAI.Analysis.DifferentialForms.Manifold
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicClasses.Constructions
open Mumford.Betti Mumford.SmoothFormBettiNeighborhood
open MumfordUpstream.ClosedProjectiveDeRhamColumn
open MumfordUpstream.ProjectiveClosedRotationCodifferential

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1200
set_option maxHeartbeats 3300000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev c := ComplexShape.up ℕ

local instance {X : TopCat.{0}} : HasCoproducts.{0} (FormSheaves X) :=
  Mumford.SmallSheafCoproducts.complex X

private theorem closedForm_augmentation_boundary
    (A : SimplicialObject.Augmented SmoothProjectiveSchemeCat)
    (n : ℕ) (a : (augmentedProjectiveBase A).componentClosedForms (n+1+1))
    (ha : schemeBettiMap (ModuleCat.of ℂ ℂ) (n+1+1) (augmentedProjectiveMap A)
      ((augmentedProjectiveBase A).closedFormBettiClass (n+1+1) a) = 0) :
    let S := augmentedProjectiveTerm A
    let K := projectiveDeRhamDoubleComplex S
    ∃ b : (K.total c).X (n+1),
      (K.total c).d (n+1) (n+1+1) b =
        K.ιTotal c 0 (n+1+1) (n+1+1) (Nat.zero_add _)
          (componentSmoothPullback (augmentedProjectiveMap A) (n+1+1) a.val) := by
  let X := augmentedProjectiveBase A
  let S := augmentedProjectiveTerm A
  let f := augmentedProjectiveMap A
  let K := projectiveDeRhamDoubleComplex S
  let T := K.total c
  let ε := augmentationToTotal K (simplicialProjectiveAugmentation S X f)
    (augmentedProjective_horizontal_zero A)
  let : ∀ i : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety i).analyticSpace :=
    fun _ => borel _
  let : ∀ i : irreducibleComponents X.carrier, BorelSpace (X.componentVariety i).analyticSpace :=
    fun _ => ⟨rfl⟩
  let aH := componentClosedHarmonicPart X (n+1) a
  have hH : schemeBettiMap (ModuleCat.of ℂ ℂ) (n+1+1) f
      (componentHarmonicBettiClass X (n+1) aH) = 0 := by
    rw [show componentHarmonicBettiClass X (n+1) aH = X.closedFormBettiClass (n+1+1) a from
      componentClosedHarmonicPart_class X (n+1) a]
    exact ha
  obtain ⟨b,hb⟩ := harmonicRestriction_simplicial_total_boundary S X f
    (augmentedProjective_horizontal_zero A) n aH hH
  obtain ⟨ξ,hξ⟩ := component_closed_harmonic_remainder_exact X (n+1) a
  have hξ' : X.componentDeRhamComplex.d (n+1) (n+1+1) ξ = a.val-aH.val := by
    rw [X.componentDeRhamComplex_d_apply, ← X.componentIncomingExteriorDerivative_succ]
    exact hξ
  have hε := ConcreteCategory.congr_hom (ε.comm (n+1) (n+1+1)) ξ
  change T.d (n+1) (n+1+1) (ε.f (n+1) ξ) =
    ε.f (n+1+1) (X.componentDeRhamComplex.d (n+1) (n+1+1) ξ) at hε
  change T.d (n+1) (n+1+1) b = ε.f (n+1+1) aH.val at hb
  refine ⟨b + ε.f (n+1) ξ,?_⟩
  change T.d (n+1) (n+1+1) (b + ε.f (n+1) ξ) = ε.f (n+1+1) a.val
  rw [map_add,hb,hε,← map_add,hξ']
  congr 1
  abel

variable {U : CS} {W : Variety} {j : U ⟶ W.toOver} (D : CompactSNCBoundary W j)

/-- The zeroth Čech-column form is the pullback of the original global
smooth form along the augmentation. -/
abbrev CompactSNCBoundary.globalFormOnZerothTerm (n : ℕ)
    (β : ManifoldDeRham.manifoldClosedForms W.analyticModel W.analyticSpace n) :
    (D.tupleCoproduct (.mk 0)).componentForms n :=
  componentSmoothPullback D.zerothAugmentation n (presentationClosedForm W n β).val

theorem CompactSNCBoundary.globalFormOnZerothTerm_restrict (n : ℕ)
    (β : ManifoldDeRham.manifoldClosedForms W.analyticModel W.analyticSpace n)
    (t : D.Tuple (.mk 0)) (i : irreducibleComponents (D.tupleStratum t).carrier) :
    componentSmoothPullback (D.tupleIncl t) n (D.globalFormOnZerothTerm n β) i =
      (projectiveClosedPullback (Image.inclusion (D.tupleStratum t) i ≫ D.tupleAmbient t) n β).val := by
  change componentSmoothPullback (D.tupleIncl t) n
    (componentSmoothPullback D.zerothAugmentation n (presentationClosedForm W n β).val) i = _
  rw [← componentSmoothPullback_comp,D.tupleIncl_zerothAugmentation]
  exact componentSmoothPullback_presentationClosedForm (D.tupleAmbient t) n β i

theorem CompactSNCBoundary.globalFormOnZerothTerm_deRhamFormLinear (n : ℕ)
    (β : ManifoldDeRham.manifoldClosedForms W.analyticModel W.analyticSpace n) :
    D.deRhamFormLinear (.mk 0) n (D.globalFormOnZerothTerm n β) =
      D.deRhamTermLift (.mk 0) n
        (fun t => columnFormHom (D.tupleAmbient t) n
          (ambientComponentForms (D.tupleAmbient t) n β.val)) := by
  apply D.deRhamTerm_hom_ext
  intro t
  rw [D.deRhamFormLinear_projection,D.deRhamTermLift_projection]
  apply congrArg (columnFormHom (D.tupleAmbient t) n)
  funext i
  exact D.globalFormOnZerothTerm_restrict n β t i

/-- Translate the projective-form primitive to an actual sheaf cochain in
the Čech total, using the literal global closed representative. -/
theorem CompactSNCBoundary.exists_globalFormTotalPrimitive (n : ℕ)
    (β : ManifoldDeRham.manifoldClosedForms W.analyticModel W.analyticSpace (n+1+1))
    (ha : schemeBettiMap (ModuleCat.of ℂ ℂ) (n+1+1) D.zerothAugmentation
      (bettiClass W.analyticModel W.analyticSpace (n+1+1) β.val β.property) = 0) :
    ∃ b : standardConstantSheaf (schemeComplexPointsFunctor.obj W.toOver) ⟶ D.closedFormTotal.X (n+1),
      D.deRhamFormLinear (.mk 0) (n+1+1) (D.globalFormOnZerothTerm (n+1+1) β) ≫
        D.deRhamBicomplex.ιTotal c 0 (n+1+1) (n+1+1) (Nat.zero_add _) =
      b ≫ D.closedFormTotal.d (n+1) (n+1+1) := by
  have h : schemeBettiMap (ModuleCat.of ℂ ℂ) (n+1+1) D.zerothAugmentation
      (W.presentation.closedFormBettiClass (n+1+1) (presentationClosedForm W (n+1+1) β)) = 0 := by
    rw [presentationClosedForm_BettiClass, ← projectiveBettiClass_eq]
    exact ha
  obtain ⟨b,hb⟩ := closedForm_augmentation_boundary D.augmentedTupleNerve n
    (presentationClosedForm W (n+1+1) β) h
  exact D.exists_closedFormTotalPrimitive (n+1) (D.globalFormOnZerothTerm (n+1+1) β) b hb

/-- Choose the global form representing the given rational class and
produce an actual boundary primitive on the closed SNC total. -/
theorem CompactSNCBoundary.exists_rationalClassGlobalFormTotalPrimitive (n : ℕ)
    (a : W.rationalCohomology (n+1+1)) (ha : ∀ i, pullback (D.inclusion i) (n+1+1) a = 0) :
    ∃ β : ManifoldDeRham.manifoldClosedForms W.analyticModel W.analyticSpace (n+1+1),
      bettiClass W.analyticModel W.analyticSpace (n+1+1) β.val β.property =
        W.rationalCohomologyInclusion (n+1+1) a ∧
      ∃ b : standardConstantSheaf (schemeComplexPointsFunctor.obj W.toOver) ⟶ D.closedFormTotal.X (n+1),
        D.deRhamTermLift (.mk 0) (n+1+1)
          (fun t => columnFormHom (D.tupleAmbient t) (n+1+1)
            (ambientComponentForms (D.tupleAmbient t) (n+1+1) β.val)) ≫
          D.deRhamBicomplex.ιTotal c 0 (n+1+1) (n+1+1) (Nat.zero_add _) =
          b ≫ D.closedFormTotal.d (n+1) (n+1+1) := by
  obtain ⟨β,hβ,_⟩ := exists_projectiveClosedRepresentative W (n+1+1) (W.rationalCohomologyInclusion (n+1+1) a)
  refine ⟨β,hβ,?_⟩
  rw [← D.globalFormOnZerothTerm_deRhamFormLinear]
  apply D.exists_globalFormTotalPrimitive n β
  rw [hβ]
  exact D.zerothAugmentation_rationalClass_eq_zero (n+1+1) a ha

#print axioms CompactSNCBoundary.globalFormOnZerothTerm_restrict
#print axioms CompactSNCBoundary.globalFormOnZerothTerm_deRhamFormLinear
#print axioms CompactSNCBoundary.exists_rationalClassGlobalFormTotalPrimitive

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
