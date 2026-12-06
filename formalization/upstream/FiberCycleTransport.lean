import OAI.AlgebraicGeometry.Divisors.LineBundles.Principal.FiberOpenCycleClass
import OAI.AlgebraicTopology.Cohomology.Singular.Homotopy

/-!
# Transport of the class of a Cartier fiber cycle

On a local topological trivialization, two inclusions of the same fiber
model joined by a base path induce the same Betti pullback. The native
principal-fiber comparison identifies each pullback with the actual
Cartier fiber cycle of the closure of a given algebraic cycle.
-/

namespace Mumford.FiberCycleTransport

open CategoryTheory AlgebraicGeometry TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.CycleClass.Thom.Scheme.SectionEvaluation.Constructions
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev ComplexScheme := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev CyclePoint {X : Scheme.{0}} (f : X ⟶ Foundations.Scheme.ProjectiveSpace.complexBase)
    (d : ℕ) := Graded.GlobalSpecialization.BundleCycles.SchemeDimensionCyclePoint f d
private abbrev dimension {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Foundations.Scheme.ProjectiveSpace.complexBase) :=
  Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension f
private abbrev differentialDimension {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Foundations.Scheme.ProjectiveSpace.complexBase) :=
  Betti.AffineDimension.Realization.functionFieldDifferentialDimension f
private abbrev analyticPoints := ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints
private abbrev points := ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor
private abbrev cycleClass (X : ComplexScheme) [IsIntegral X.left] [Smooth X.hom]
    [AlgebraicGeometry.IsNoetherian X.left] [MetrizableSpace (analyticPoints X)]
    (d p : ℕ) (hd : d + p = dimension X.hom) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass X d p hd

/-- A point fiber cut by a parameter on the smooth affine-base chart, with
the local principal-ideal equation used in the Betti cycle-class theorem. -/
structure PrincipalFiber (Y : ComplexScheme) [IsIntegral Y.left] (d p : ℕ) where
  X : ComplexScheme
  [integral : IsIntegral X.left]
  [smooth : Smooth X.hom]
  [noetherian : AlgebraicGeometry.IsNoetherian X.left]
  [metrizable : MetrizableSpace (analyticPoints X)]
  inclusion : X ⟶ Y
  [closedImmersion : IsClosedImmersion inclusion.left]
  equation : Γ(Y.left, ⊤)
  zeroRange : Set.range inclusion.left = (Y.left.basicOpen equation : Set Y.left)ᶜ
  dimensionDrop : differentialDimension X.hom + 1 = differentialDimension Y.hom
  localEquation : ∀ x : analyticPoints X, ∃ (V : Y.left.Opens), IsAffineOpen V ∧
    points.map inclusion x ∈ analyticOpen Y V ∧
    RingHom.ker (inclusion.left.app V).hom =
      Ideal.span {Y.left.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op equation}
  fiberCodimension : d + p = dimension X.hom

attribute [instance] PrincipalFiber.integral PrincipalFiber.smooth PrincipalFiber.noetherian
  PrincipalFiber.metrizable PrincipalFiber.closedImmersion

variable {Y : ComplexScheme} {d p : ℕ}

/-- The ambient closure of the cycle in the indicated open. -/
def closureCycle {O : Scheme.{0}} [AlgebraicGeometry.IsNoetherian O]
    (a : O ⟶ Y.left) [IsOpenImmersion a] (c : CyclePoint (a ≫ Y.hom) (d + 1) →₀ ℚ) :
    CyclePoint Y.hom (d + 1) →₀ ℚ :=
  Open.CycleRestriction.BundleCycles.openDimensionCycleExtension a Y.hom (d + 1) c

/-- The fiber specialization retains the actual multiplicities of the
principal Cartier intersection cycle. -/
def specializedCycle [IsIntegral Y.left] [AlgebraicGeometry.IsNoetherian Y.left] (F : PrincipalFiber Y d p)
    (c : CyclePoint Y.hom (d + 1) →₀ ℚ) : CyclePoint F.X.hom d →₀ ℚ :=
  DimensionChow.BundleCycles.dimensionCycleTransport F.inclusion.w d
    (Principal.CartierFiber.BundleCycles.principalCartierFiberCycleMap F.inclusion.left F.equation Y.hom d c)

/-- The ambient class of the closure has the same codimension as its
Cartier fiber specialization. -/
theorem ambientCodimension [IsIntegral Y.left] [Smooth Y.hom] (F : PrincipalFiber Y d p) :
    (d + 1) + p = dimension Y.hom :=
  Principal.FiberOpenCycleClass.BundleCycles.principalFiberClosure_codimension F.dimensionDrop d p
    F.fiberCodimension

/-- Specialization of the ambient cycle class to an actual principal
fiber, reusing the upstream supported Gysin comparison. -/
theorem specializedCycle_class [IsIntegral Y.left] [Smooth Y.hom] [AlgebraicGeometry.IsNoetherian Y.left]
    [MetrizableSpace (analyticPoints Y)] (F : PrincipalFiber Y d p)
    {O : Scheme.{0}} [AlgebraicGeometry.IsNoetherian O] (a : O ⟶ Y.left) [IsOpenImmersion a]
    (ha : Set.range a ⊆ Y.left.basicOpen F.equation)
    (c : CyclePoint (a ≫ Y.hom) (d + 1) →₀ ℚ) :
    schemeBettiMap Q (2 * p) F.inclusion
      (cycleClass Y (d + 1) p
        (ambientCodimension F) (closureCycle a c)) =
      cycleClass F.X d p F.fiberCodimension
        (specializedCycle F (closureCycle a c)) :=
  Principal.FiberOpenCycleClass.BundleCycles.principalFiber_absoluteClass_openExtension F.inclusion F.equation
    F.zeroRange F.dimensionDrop F.localEquation a ha d p F.fiberCodimension c

/-- Include the fiber of a local product model at the specified base point. -/
def familyInclusion {B T : TopCat.{0}} (e : TopCat.of (B × T) ⟶ points.obj Y) (b : B) :
    T ⟶ points.obj Y := TopCat.ofHom (ContinuousMap.prodMk (.const T b) (.id T)) ≫ e

private def familyInclusionHomotopy {B T : TopCat.{0}} (e : TopCat.of (B × T) ⟶ points.obj Y)
    {b₀ b₁ : B} (γ : Path b₀ b₁) : TopCat.Homotopy (familyInclusion e b₀) (familyInclusion e b₁) where
  toContinuousMap := e.hom.comp (ContinuousMap.prodMap γ.toContinuousMap (.id T))
  map_zero_left x := by change e (γ 0, x) = e (b₀, x); rw [γ.source]
  map_one_left x := by change e (γ 1, x) = e (b₁, x); rw [γ.target]

/-- The genuine Cartier fiber cycle classes at the ends of a base path
give the same native Betti class in the local fiber model. The two
identification maps and their compatibility with the local trivialization
are explicit hypotheses. -/
theorem specializedCycle_class_transport [IsIntegral Y.left] [Smooth Y.hom]
    [AlgebraicGeometry.IsNoetherian Y.left] [MetrizableSpace (analyticPoints Y)]
    (F₀ F₁ : PrincipalFiber Y d p) {O : Scheme.{0}} [AlgebraicGeometry.IsNoetherian O]
    (a : O ⟶ Y.left) [IsOpenImmersion a] (ha₀ : Set.range a ⊆ Y.left.basicOpen F₀.equation)
    (ha₁ : Set.range a ⊆ Y.left.basicOpen F₁.equation) (c : CyclePoint (a ≫ Y.hom) (d + 1) →₀ ℚ)
    {B T : TopCat.{0}} (e : TopCat.of (B × T) ⟶ points.obj Y) {b₀ b₁ : B} (γ : Path b₀ b₁)
    (t₀ : T ⟶ points.obj F₀.X) (t₁ : T ⟶ points.obj F₁.X)
    (ht₀ : t₀ ≫ points.map F₀.inclusion = familyInclusion e b₀)
    (ht₁ : t₁ ≫ points.map F₁.inclusion = familyInclusion e b₁) :
    Functor.singularCohomologyPullback Q t₀ (2 * p)
      (cycleClass F₀.X d p F₀.fiberCodimension
        (specializedCycle F₀ (closureCycle a c))) =
    Functor.singularCohomologyPullback Q t₁ (2 * p)
      (cycleClass F₁.X d p F₁.fiberCodimension
        (specializedCycle F₁ (closureCycle a c))) := by
  rw [← specializedCycle_class F₀ a ha₀ c, ← specializedCycle_class F₁ a ha₁ c]
  let v := cycleClass Y (d + 1) p
    (ambientCodimension F₀) (closureCycle a c)
  change Functor.singularCohomologyPullback Q t₀ (2 * p)
      (Functor.singularCohomologyPullback Q (points.map F₀.inclusion) (2 * p) v) =
    Functor.singularCohomologyPullback Q t₁ (2 * p)
      (Functor.singularCohomologyPullback Q (points.map F₁.inclusion) (2 * p) v)
  have h := Homotopy.singularCohomologyPullback_eq Q (familyInclusionHomotopy e γ) (2 * p)
  rw [← ht₀, ← ht₁, Functor.singularCohomologyPullback_comp, Functor.singularCohomologyPullback_comp] at h
  exact ConcreteCategory.congr_hom h v

#print axioms specializedCycle_class
#print axioms specializedCycle_class_transport

end

end Mumford.FiberCycleTransport
