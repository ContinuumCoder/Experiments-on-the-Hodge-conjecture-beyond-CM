import OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Cup
import OAI.AlgebraicGeometry.Divisors.LineBundles.Graph.ChowNaturality
import OAI.AlgebraicGeometry.Divisors.LineBundles.Geometric.GraphPullback
import OAI.AlgebraicGeometry.CycleClass.Thom.Exterior
import OAI.AlgebraicGeometry.CycleClass.Thom.GeometricTrace
import OAI.AlgebraicGeometry.Cycles.Functoriality.DimensionPreserving

/-! # Algebraic correspondences on Betti cohomology

The action of a cycle on a product is pullback, cup product with its class,
and proper pushforward. The operations below are the geometric ones from
OpenAI's `math/lean` development. They preserve the image of the genuine
rational cycle-class map. This is used to transport and compose the cycle
constructions in §4.
-/

namespace Mumford.GeometricCorrespondences

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles

abbrev Variety := IntegralProjectiveVariety

/-- The graph pullback input for `CMReduction.CycleOperations`. The construction
uses the same native declarations as `CMReduction.Established.geometricPullback`;
only the source modules used by this proof are imported here. -/
theorem graphPullbackInput : CycleOperations.CM.Construction.LineBundleCyclesInput := by
  intro X Y f p
  let clX := Divisors.LineBundles.Geometric.CycleClass.BundleCycles.geometricCycleClassQ X p
  let clY := Divisors.LineBundles.Geometric.CycleClass.BundleCycles.geometricCycleClassQ Y p
  let pull := Divisors.LineBundles.Graph.ChowPullback.BundleCycles.graphChowPullback f p
  have hclX := Divisors.LineBundles.Geometric.CycleClass.BundleCycles.geometricCycleClassQ_isGeometric X p
  have hclY := Divisors.LineBundles.Geometric.CycleClass.BundleCycles.geometricCycleClassQ_isGeometric Y p
  have hpull := Divisors.LineBundles.Geometric.GraphPullback.BundleCycles.graphChowPullback_isGeometric f p
  refine ⟨clX, clY, pull, hclX, hclY, hpull, ?_,
    Divisors.LineBundles.Graph.ChowNaturality.BundleCycles.graphChowPullback_cycleClass f p⟩
  intro clX' clY' pull' hX' hY' hpull'
  exact ⟨Divisors.LineBundles.Geometric.CycleClass.BundleCycles.geometricCycleClassQ_eq_of_isGeometric X p clX' hX',
    Divisors.LineBundles.Geometric.CycleClass.BundleCycles.geometricCycleClassQ_eq_of_isGeometric Y p clY' hY',
    Divisors.LineBundles.Geometric.MapCharacterization.BundleCycles.isGeometricGraphPullback_unique f p pull' pull hpull' hpull⟩

def evenPullback {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (p : ℕ) :
    Y.rationalCohomology (p + p) →ₗ[ℚ] X.rationalCohomology (p + p) :=
  (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) (p + p) f).hom

theorem evenPullback_preserves_algebraic {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (p : ℕ) (a : Y.rationalCohomology (p + p)) (ha : a ∈ Y.geometricAlgebraicClasses p) :
    evenPullback f p a ∈ X.geometricAlgebraicClasses p := by
  rw [← IntegralPresentation.CM.Construction.integral_presentation_geometricClasses Y p] at ha
  rw [← IntegralPresentation.CM.Construction.integral_presentation_geometricClasses X p]
  exact CycleOperations.CM.Construction.rational_pullback_algebraic graphPullbackInput
    X.presentation Y.presentation f p a ha

def degreeCast (X : Variety) {m n : ℕ} (h : m = n) :
    X.rationalCohomology m →ₗ[ℚ] X.rationalCohomology n := by
  subst n
  exact LinearMap.id

theorem degreeCast_apply (X : Variety) {m n : ℕ} (h : m = n) (a : X.rationalCohomology m) :
    degreeCast X h a = cast (congrArg (fun t => (X.rationalCohomology t : Type)) h) a := by
  subst n
  rfl

def evenCup (X : Variety) (p q : ℕ) :
    X.rationalCohomology (p + p) →ₗ[ℚ]
      X.rationalCohomology (q + q) →ₗ[ℚ] X.rationalCohomology ((p + q) + (p + q)) :=
  (OAI.AlgebraicTopology.Products.CupCohomology.singularCohomologyCup (R := ℚ)
    (Betti.Scheme.schemePointSpace X.toOver) (p + p) (q + q)).compr₂
      (degreeCast X (add_add_add_comm p p q q))

theorem evenCup_preserves_algebraic (X : Variety) (p q : ℕ)
    (a : X.rationalCohomology (p + p)) (b : X.rationalCohomology (q + q))
    (ha : a ∈ X.geometricAlgebraicClasses p) (hb : b ∈ X.geometricAlgebraicClasses q) :
    evenCup X p q a b ∈ X.geometricAlgebraicClasses (p + q) := by
  simpa only [evenCup, LinearMap.compr₂_apply, degreeCast_apply] using
    Cup.CM.Construction.rational_cup_algebraic graphPullbackInput
      CycleClass.Thom.Exterior.cycle_class_exterior X p q a b ha hb

/-- A cycle kernel on an actual product, with the degrees of its action. -/
structure Correspondence (X Y : Variety) (p q : ℕ) where
  product : Variety
  first : product.toOver ⟶ X.toOver
  second : product.toOver ⟶ Y.toOver
  isProduct : IsLimit (BinaryFan.mk first second)
  proper : IsProper second.left
  codimension : ℕ
  degreeEquation : codimension + p + Y.complexDimension = q + product.complexDimension
  cycle : RationalDimensionCycle product codimension

namespace Correspondence

variable {X Y : Variety} {p q : ℕ}

def action (Γ : Correspondence X Y p q) :
    X.rationalCohomology (p + p) →ₗ[ℚ] Y.rationalCohomology (q + q) :=
  (Cycles.Functoriality.UnitCap.cohomologyPushforward Γ.second Γ.proper
    (Γ.codimension + p) q Γ.degreeEquation).comp
      ((evenCup Γ.product Γ.codimension p (Γ.product.geometricCycleClassMap Γ.codimension Γ.cycle)).comp
        (evenPullback Γ.first p))

/-- Applying an algebraic correspondence to a cycle class again gives the
class of an algebraic cycle, with the codimension of the target specified. -/
theorem action_preserves_algebraic (Γ : Correspondence X Y p q)
    (a : X.rationalCohomology (p + p)) (ha : a ∈ X.geometricAlgebraicClasses p) :
    Γ.action a ∈ Y.geometricAlgebraicClasses q := by
  apply CycleOperations.CM.Construction.rational_pushforward_algebraic
    Cycles.Functoriality.DimensionPreserving.Construction.cycleClass_proper_pushforward
  exact evenCup_preserves_algebraic Γ.product Γ.codimension p _ _
    ⟨Γ.cycle, rfl⟩ (evenPullback_preserves_algebraic Γ.first p a ha)

end Correspondence

end

#print axioms Correspondence.action_preserves_algebraic

end Mumford.GeometricCorrespondences
