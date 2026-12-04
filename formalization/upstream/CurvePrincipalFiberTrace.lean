import MumfordUpstream.CurveFiberCycleTrace
import OAI.AlgebraicGeometry.Divisors.LineBundles.Integral.PresentationCycleComparison
import OAI.AlgebraicGeometry.Divisors.LineBundles.PresentationGradedClass
import OAI.AlgebraicGeometry.Divisors.LineBundles.Principal.FiberOpenCycleClass
import OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedAbsoluteOpenClass

/-! # Cartier specialization followed by the trace of a curve fibre -/

namespace MumfordUpstream.CurvePrincipalFiberTrace

open CategoryTheory TopologicalSpace _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedAbsoluteClass.BundleCycles
open OAI.AlgebraicGeometry.CycleClass.Thom.Scheme.SectionEvaluation.Constructions
open MumfordUpstream.CurveFiberCycleTrace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev Variety := Mumford.Betti.Variety
private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Coeff := ModuleCat.of ℚ ℚ
private abbrev dimension {X : _root_.AlgebraicGeometry.Scheme} [IsIntegral X]
    (f : X ⟶ Foundations.Scheme.ProjectiveSpace.complexBase) :=
  Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension f
private abbrev differentialDimension {X : _root_.AlgebraicGeometry.Scheme} [IsIntegral X]
    (f : X ⟶ Foundations.Scheme.ProjectiveSpace.complexBase) :=
  Betti.AffineDimension.Realization.functionFieldDifferentialDimension f
private abbrev PointCycle {X : _root_.AlgebraicGeometry.Scheme}
    (f : X ⟶ Foundations.Scheme.ProjectiveSpace.complexBase) (d : ℕ) :=
  Graded.GlobalSpecialization.BundleCycles.SchemeDimensionCyclePoint f d →₀ ℚ
private abbrev complexPoints := ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints
private abbrev prod := Mumford.GeometricCorrespondences.nativeProduct
private abbrev pr := Mumford.GeometricCorrespondences.nativeProductSnd

/-- Closing the cycle restricted to an open recovers every coefficient when
the generic points of its support all lie in that open. -/
theorem openCycleClosure_eq_of_genericPoints
    {A Y : _root_.AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsNoetherian A]
    (j : A ⟶ Y) [IsOpenImmersion j] (f : Y ⟶ Foundations.Scheme.ProjectiveSpace.complexBase) (d : ℕ)
    (z : PointCycle f d) (h : ∀ q ∈ z.support, q.val ∈ Set.range j) :
    Open.CycleRestriction.BundleCycles.openDimensionCycleExtension j f d
      (Open.CycleRestriction.BundleCycles.openDimensionCycleRestriction j f d z) = z := by
  let e := Open.CycleRestriction.BundleCycles.openDimensionPointEmbedding j f d
  have he : (z.support : Set _) ⊆ Set.range e := by
    intro q hq
    obtain ⟨x, hx⟩ := h q hq
    have hd := ImmersionDimension.BundleCycles.pointClosure_dimension_immersion j f x
    rw [hx] at hd
    exact ⟨⟨x, hd.symm.trans q.property⟩, Subtype.ext hx⟩
  change Finsupp.mapDomain e (Finsupp.comapDomain e z e.injective.injOn) = z
  rw [← Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_comapDomain he]

local instance (C F : Variety) : IsIntegral (prod C F).carrier :=
  (prod C F).property

local instance (C F : Variety) : IsIntegral (prod C F).toOver.left :=
  (prod C F).property

local instance (C F : Variety) : Smooth (prod C F).toOver.hom :=
  (prod C F).presentation.smooth

/-- View the rational geometric cycle in its actual complementary
dimension grading. Both maps preserve its original coefficients. -/
def projectiveGradedCycle (X : Variety) (d p : ℕ)
    (hd : d + p = dimension X.structureMap) :
    RationalDimensionCycle X p →ₗ[ℚ] PointCycle X.structureMap d :=
  (PresentationGradedCycle.BundleCycles.presentationGradedCycle X.presentation p d hd).comp
    (Integral.PresentationCycleComparison.BundleCycles.integralVarietyPresentationCycle X p)

/-- For the geometric cycle stored on an integral projective variety, the
canonical dimension-graded class gives exactly the native Betti class. -/
theorem projectiveGradedCycle_class (X : Variety) (d p : ℕ)
    (hd : d + p = dimension X.structureMap) (z : RationalDimensionCycle X p) :
    schemeGradedCycleClass X.toOver d p hd (projectiveGradedCycle X d p hd z) =
    X.rationalCycleClass p z := by
  change schemeGradedCycleClass X.presentation.toOver d p hd _ = _
  rw [projectiveGradedCycle, LinearMap.comp_apply, PresentationGradedClass.BundleCycles.presentationGradedCycle_class,
    Integral.PresentationCycleComparison.BundleCycles.integralVarietyPresentationCycle_class,
    CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]

private theorem projectiveGradedCycle_absolute_class (X : Variety) (d p : ℕ)
    (hd : d + p = dimension X.structureMap) (z : RationalDimensionCycle X p) :
    schemeBettiDegreeEquiv X.toOver (two_mul p)
      (schemeGradedAbsoluteCycleClass X.toOver d p hd (projectiveGradedCycle X d p hd z)) =
    X.rationalCycleClass p z := by
  have e := DFunLike.congr_fun (schemeGradedCycleClass_eq_degreeEquiv X.toOver d p hd)
    (projectiveGradedCycle X d p hd z)
  exact e.symm.trans (projectiveGradedCycle_class X d p hd z)

variable {C F : Variety}
  {Y : CS} [IsIntegral Y.left] [Smooth Y.hom] [AlgebraicGeometry.IsNoetherian Y.left]
  [MetrizableSpace (complexPoints Y)]

private theorem productDimension (hC : C.complexDimension = 1) :
    (prod C F).complexDimension = F.complexDimension + 1 :=
  (Mumford.GeometricCorrespondences.nativeProduct_dim C F).trans (by rw [hC, Nat.add_comm])

private theorem productDegree (hC : C.complexDimension = 1) (hF : F.complexDimension = 4) :
    2 + 3 = dimension (prod C F).structureMap :=
  calc
    2 + 3 = F.complexDimension + 1 := by omega
    _ = (prod C F).complexDimension := (productDimension hC).symm
    _ = dimension (prod C F).structureMap := (prod C F).complexDimension_eq_transcendenceDimension

variable (hC : C.complexDimension = 1) (hF : F.complexDimension = 4)
  (i : (prod C F).toOver ⟶ Y) [IsClosedImmersion i.left]
  (s : Γ(Y.left, ⊤))
  (hzero : Set.range i.left = (Y.left.basicOpen s : Set Y.left)ᶜ)
  (hi : differentialDimension (prod C F).structureMap + 1 = differentialDimension Y.hom)
  (hlocal : ∀ x : complexPoints (prod C F).toOver, ∃ (U : Y.left.Opens), IsAffineOpen U ∧
    ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints.map i x ∈ analyticOpen Y U ∧
    RingHom.ker (i.left.app U).hom =
      Ideal.span {Y.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s})
  {U : _root_.AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsNoetherian U]
  (j : U ⟶ Y.left) [IsOpenImmersion j] (hj : Set.range j ⊆ Y.left.basicOpen s)

private abbrev closure (c : PointCycle (j ≫ Y.hom) 3) :=
  Open.CycleRestriction.BundleCycles.openDimensionCycleExtension j Y.hom 3 c

omit [AlgebraicGeometry.IsNoetherian Y.left] [MetrizableSpace (complexPoints Y)] in
private theorem closureDegree (hhC : C.complexDimension = 1) (hhF : F.complexDimension = 4)
    (h : differentialDimension (prod C F).structureMap + 1 = differentialDimension Y.hom) :
    3 + 3 = dimension Y.hom := by
  let A := (prod C F).toOver
  let : Smooth A.hom := (prod C F).presentation.smooth
  exact Principal.FiberOpenCycleClass.BundleCycles.principalFiberClosure_codimension
    (X := A) h 2 3 (productDegree hhC hhF)

/-- Intersect the closure with the actual principal fibre, keeping the
length of each fibre component. -/
def specialized (c : PointCycle (j ≫ Y.hom) 3) : PointCycle (prod C F).structureMap 2 :=
  DimensionChow.BundleCycles.dimensionCycleTransport i.w 2
    (Principal.CartierFiber.BundleCycles.principalCartierFiberCycleMap i.left s Y.hom 2 (closure j c))

include hzero hlocal hj in
/-- If the actual Cartier fibre cycle is the sum of the indicated sheet
cycles, the proper trace of the restriction of the ambient Betti class is
the sum of the surface classes with the given coefficients. The sole cycle
comparison is an equality of rational cycles with their multiplicities. -/
theorem trace_principalFiber {ι : Type} [Fintype ι]
    (x : ι → complexPoints C.toOver) (z : ι → RationalDimensionCycle F 2) (v : ι → ℚ)
    (c : PointCycle (j ≫ Y.hom) 3)
    (hcycles : specialized i s j c = projectiveGradedCycle (prod C F) 2 3 (productDegree hC hF)
      (∑ a, v a • sectionCycle (productDimension hC) (pointSection (F := F) (x a)) 2 (z a))) :
    Mumford.Betti.pushforward (pr C F) 6 4 4
      (by rw [productDimension (F := F) hC, hF]) (by rw [hF])
      (Betti.Scheme.schemeBettiMap Coeff 6 i
        (schemeGradedAbsoluteCycleClass Y 3 3 (closureDegree hC hF hi) (closure j c))) =
    ∑ a, v a • F.rationalCycleClass 2 (z a) := by
  have hi' : differentialDimension (prod C F).toOver.hom + 1 = differentialDimension Y.hom := hi
  have hD : 2 + 3 = dimension (prod C F).toOver.hom := productDegree hC hF
  have h := Principal.FiberOpenCycleClass.BundleCycles.principalFiber_absoluteClass_openExtension
    i s hzero hi' hlocal j hj 2 3 hD c
  change Betti.Scheme.schemeBettiMap Coeff 6 i
      (schemeGradedAbsoluteCycleClass Y 3 3 (closureDegree hC hF hi) (closure j c)) =
    schemeGradedAbsoluteCycleClass (prod C F).toOver 2 3 (productDegree hC hF)
      (specialized i s j c) at h
  rw [h, hcycles]
  let d := productDegree hC hF
  let w := ∑ a, v a • sectionCycle (productDimension hC) (pointSection (F := F) (x a)) 2 (z a)
  have K : schemeGradedAbsoluteCycleClass (prod C F).toOver 2 3 d
      (projectiveGradedCycle (prod C F) 2 3 d w) = (prod C F).rationalCycleClass 3 w :=
    projectiveGradedCycle_absolute_class (prod C F) 2 3 d w
  change Mumford.Betti.pushforward (pr C F) 6 4 4 _ _
    (schemeGradedAbsoluteCycleClass (prod C F).toOver 2 3 d (projectiveGradedCycle (prod C F) 2 3 d w)) = _
  rw [K]
  exact pushforward_pointSheet hC hF x z v

include hzero hi hlocal hj in
/-- The same formula for the actual compact correspondence class. Passing
through the affine-base chart is literal restriction of rational cycles and
literal Betti pullback. The cycle equalities retain all coefficients. -/
theorem trace_compactPrincipalFiber {P : Variety} (η : Y ⟶ P.toOver) [IsOpenImmersion η.left]
    (hP : 3 + 3 = dimension P.structureMap) (w : RationalDimensionCycle P 3)
    {ι : Type} [Fintype ι]
    (x : ι → complexPoints C.toOver) (z : ι → RationalDimensionCycle F 2) (v : ι → ℚ)
    (c : PointCycle (j ≫ Y.hom) 3)
    (hclosure : Open.GradedOverRestriction.BundleCycles.openOverGradedRestriction η 3
      (projectiveGradedCycle P 3 3 hP w) = closure j c)
    (hcycles : specialized i s j c = projectiveGradedCycle (prod C F) 2 3 (productDegree hC hF)
      (∑ a, v a • sectionCycle (productDimension hC) (pointSection (F := F) (x a)) 2 (z a))) :
    Mumford.Betti.pushforward (pr C F) 6 4 4
      (by rw [productDimension (F := F) hC, hF]) (by rw [hF])
      (Mumford.Betti.pullback (i ≫ η) 6 (P.rationalCycleClass 3 w)) =
    ∑ a, v a • F.rationalCycleClass 2 (z a) := by
  have e := DFunLike.congr_fun
    (Scheme.GradedAbsoluteOpenClass.BundleCycles.schemeGradedAbsoluteCycleClass_openRestriction η 3 3 hP)
    (projectiveGradedCycle P 3 3 hP w)
  change schemeGradedAbsoluteCycleClass Y 3 3 (closureDegree hC hF hi)
    (Open.GradedOverRestriction.BundleCycles.openOverGradedRestriction η 3
      (projectiveGradedCycle P 3 3 hP w)) = Betti.Scheme.schemeBettiMap Coeff 6 η
      (schemeGradedAbsoluteCycleClass P.toOver 3 3 hP (projectiveGradedCycle P 3 3 hP w)) at e
  rw [hclosure] at e
  have hp' : schemeGradedAbsoluteCycleClass P.toOver 3 3 hP
      (projectiveGradedCycle P 3 3 hP w) = P.rationalCycleClass 3 w :=
    projectiveGradedCycle_absolute_class P 3 3 hP w
  rw [hp'] at e
  have hcomp : Betti.Scheme.schemeBettiMap Coeff 6 (i ≫ η) =
      Betti.Scheme.schemeBettiMap Coeff 6 η ≫ Betti.Scheme.schemeBettiMap Coeff 6 i :=
    (Betti.Scheme.schemeBettiFunctor Coeff 6).map_comp η.op i.op
  change Mumford.Betti.pushforward (pr C F) 6 4 4 _ _
    (Betti.Scheme.schemeBettiMap Coeff 6 (i ≫ η) (P.rationalCycleClass 3 w)) = _
  rw [hcomp, ConcreteCategory.comp_apply, ← e]
  exact trace_principalFiber hC hF i s hzero hi hlocal j hj x z v c hcycles

include hzero hi hlocal hj in
/-- A horizontal compact correspondence satisfies the closure comparison
using its own restriction off the chosen fibre. The hypothesis on generic
points excludes precisely cycle components that are vertical on that fibre. -/
theorem trace_compactPrincipalFiber_of_horizontal {P : Variety} (η : Y ⟶ P.toOver)
    [IsOpenImmersion η.left] (hP : 3 + 3 = dimension P.structureMap) (w : RationalDimensionCycle P 3)
    {ι : Type} [Fintype ι]
    (x : ι → complexPoints C.toOver) (z : ι → RationalDimensionCycle F 2) (v : ι → ℚ)
    (hgen : ∀ q ∈ (Open.GradedOverRestriction.BundleCycles.openOverGradedRestriction η 3
      (projectiveGradedCycle P 3 3 hP w)).support, q.val ∈ Set.range j)
    (hcycles : specialized i s j (Open.CycleRestriction.BundleCycles.openDimensionCycleRestriction j Y.hom 3
      (Open.GradedOverRestriction.BundleCycles.openOverGradedRestriction η 3
        (projectiveGradedCycle P 3 3 hP w))) = projectiveGradedCycle (prod C F) 2 3 (productDegree hC hF)
        (∑ a, v a • sectionCycle (productDimension hC) (pointSection (F := F) (x a)) 2 (z a))) :
    Mumford.Betti.pushforward (pr C F) 6 4 4
      (by rw [productDimension (F := F) hC, hF]) (by rw [hF])
      (Mumford.Betti.pullback (i ≫ η) 6 (P.rationalCycleClass 3 w)) =
    ∑ a, v a • F.rationalCycleClass 2 (z a) := by
  let w' := Open.GradedOverRestriction.BundleCycles.openOverGradedRestriction η 3
    (projectiveGradedCycle P 3 3 hP w)
  let c := Open.CycleRestriction.BundleCycles.openDimensionCycleRestriction j Y.hom 3 w'
  exact trace_compactPrincipalFiber hC hF i s hzero hi hlocal j hj η hP w x z v c
    (openCycleClosure_eq_of_genericPoints j Y.hom 3 w' hgen).symm hcycles

#print axioms openCycleClosure_eq_of_genericPoints
#print axioms projectiveGradedCycle_class
#print axioms trace_principalFiber
#print axioms trace_compactPrincipalFiber
#print axioms trace_compactPrincipalFiber_of_horizontal

end

end MumfordUpstream.CurvePrincipalFiberTrace
