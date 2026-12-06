import MumfordUpstream.CubicWitnessCompactDimension
import MumfordUpstream.CubicResolvedIntersectionSelection
import MumfordUpstream.SmoothFromClosedPointCharts
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.SmoothReduced

/-! Constructing the integral projective model from its dense regular open. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open Mumford.Betti Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicWitnessFiniteAffineAmbient
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleSmooth.EtaleSmoothLocus

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev CS := Over ProjectiveSpace.complexBase

/-- Zariski density follows from density on actual complex points for
schemes locally of finite type over the complex numbers. -/
theorem schemeOpen_dense_of_complexPoints_dense (X : CS) [LocallyOfFiniteType X.hom]
    (V : X.left.Opens)
    (hV : Dense {x : schemeComplexPoints X | schemeComplexPoints.underlying x ∈ V}) :
    Dense (V : Set X.left) := by
  let : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  rw [dense_iff_inter_open]
  intro U hOpen hU
  obtain ⟨y,hy,hyClosed⟩ := nonempty_inter_closedPoints (Z := U) hU hOpen.isLocallyClosed
  let p : schemeComplexPoints X := Over.homMk (pointOfClosedPoint X.hom y hyClosed)
    (pointOfClosedPoint_comp X.hom y hyClosed)
  have hp : schemeComplexPoints.underlying p = y :=
    pointOfClosedPoint_apply X.hom y hyClosed _
  let W := schemeComplexPoints.underlying ⁻¹' U
  have hW : IsOpen W := hOpen.preimage schemeComplexPoints.continuous_underlying
  have hP : p ∈ W := by
    change schemeComplexPoints.underlying p ∈ U
    rwa [hp]
  obtain ⟨z,hz,hzU⟩ := (dense_iff_inter_open.mp hV) W hW ⟨p,hP⟩
  exact ⟨schemeComplexPoints.underlying z,hz,hzU⟩

/-- It suffices to lift each complex point to a chart where it belongs to
the closure of the inverse image of the given open. -/
theorem schemeOpen_dense_of_complexPoint_closures (X : CS) [LocallyOfFiniteType X.hom]
    (V : X.left.Opens)
    (h : ∀ x : schemeComplexPoints X, schemeComplexPoints.underlying x ∉ V →
      ∃ (Y : Scheme.{0}) (j : Y ⟶ X.left) (y : Y),
        j y = schemeComplexPoints.underlying x ∧ y ∈ closure (j ⁻¹' (V : Set X.left))) :
    Dense (V : Set X.left) := by
  let : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  rw [dense_iff_inter_open]
  intro W hW hN
  obtain ⟨x,hx,hxClosed⟩ := nonempty_inter_closedPoints (Z := W) hN hW.isLocallyClosed
  by_cases hxV : x ∈ V
  · exact ⟨x,hx,hxV⟩
  let p : schemeComplexPoints X := Over.homMk (pointOfClosedPoint X.hom x hxClosed)
    (pointOfClosedPoint_comp X.hom x hxClosed)
  have hp : schemeComplexPoints.underlying p = x :=
    pointOfClosedPoint_apply X.hom x hxClosed _
  obtain ⟨Y,j,y,hy,hClosure⟩ := h p (hp.symm ▸ hxV)
  have hZ : y ∈ j ⁻¹' W := by
    change j y ∈ W
    rwa [hy,hp]
  obtain ⟨z,hzW,hzV⟩ := mem_closure_iff.mp hClosure (j ⁻¹' W)
    (hW.preimage j.continuous) hZ
  exact ⟨j z,hzW,hzV⟩

/-- Pointed algebraic charts detect density before choosing an analytic
manifold structure on the total space. -/
theorem schemeOpen_dense_of_local_openMap_charts (X : CS) [LocallyOfFiniteType X.hom]
    (V : X.left.Opens)
    (h : ∀ x : schemeComplexPoints X, schemeComplexPoints.underlying x ∉ V →
      ∃ (Y Z : Scheme.{0}) (j : Y ⟶ X.left) (f : Y ⟶ Z) (y : Y) (U : Z.Opens),
        j y = schemeComplexPoints.underlying x ∧ IsOpenMap f ∧ Dense (U : Set Z) ∧
          j ⁻¹ᵁ V = f ⁻¹ᵁ U) :
    Dense (V : Set X.left) := by
  let : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  rw [dense_iff_inter_open]
  intro W hW hN
  obtain ⟨x,hx,hxClosed⟩ := nonempty_inter_closedPoints (Z := W) hN hW.isLocallyClosed
  by_cases hxV : x ∈ V
  · exact ⟨x,hx,hxV⟩
  let p : schemeComplexPoints X := Over.homMk (pointOfClosedPoint X.hom x hxClosed)
    (pointOfClosedPoint_comp X.hom x hxClosed)
  have hp : schemeComplexPoints.underlying p = x := pointOfClosedPoint_apply X.hom x hxClosed _
  obtain ⟨Y,Z,j,f,y,U,hy,hOpen,hDense,hEq⟩ := h p (hp.symm ▸ hxV)
  let W₀ := j ⁻¹' W
  have hW₀ : IsOpen W₀ := hW.preimage j.continuous
  have hY : y ∈ W₀ := by change j y ∈ W; rwa [hy,hp]
  obtain ⟨z,hz,hUz⟩ := (dense_iff_inter_open.mp (hDense.preimage hOpen)) W₀ hW₀ ⟨y,hY⟩
  refine ⟨j z,hz,?_⟩
  change z ∈ j ⁻¹ᵁ V
  rw [hEq]
  exact hUz

/-- A smooth scheme with a dense integral open is integral. -/
theorem isIntegral_of_smooth_dense_open {X U : CS} (j : U ⟶ X)
    [Smooth X.hom] [IsIntegral U.left] (hj : DenseRange j.left) : IsIntegral X.left := by
  let : IsReduced X.left :=
    OAI.ArithmeticGeometry.OrdinaryLocus.Openness.SmoothReduced.Construction.isReduced_smooth_over_field X.hom
  have hRange : IsIrreducible (range j.left) := by
    rw [← image_univ]
    exact (IrreducibleSpace.isIrreducible_univ U.left).image j.left j.left.continuous.continuousOn
  have hClosure : IsIrreducible (closure (range j.left)) := hRange.closure
  have hUniv : IsIrreducible (univ : Set X.left) := hj.closure_range ▸ hClosure
  exact (isIntegral_iff_irreducibleSpace_and_isReduced X.left).mpr
    ⟨(irreducibleSpace_def X.left).mpr hUniv,inferInstance⟩

/-- Any integral smooth projective model containing the entire regular
open of the cubic has complex dimension four. -/
theorem cubicCompactModel_dimension (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
      range (movingSectionAmbientPoint q.rows q.2))
    [IsIntegral (cubicFamilyAlgebraicOver (coefficients q.rows q.2)).left]
    (W : Variety) (u : movingCubicRegularOver q hJ ⟶ W.toOver)
    [IsOpenImmersion u.left] : W.complexDimension = 4 := by
  let : Nonempty (movingCubicRegularOver q hJ).left := movingCubicRegularOver_nonempty q hJ
  let : IsIntegral (movingCubicRegularOver q hJ).left :=
    isIntegral_of_isOpenImmersion (movingCubicRegularInclusion q hJ).left
  let : IsIntegral W.toOver.left := W.property
  have hu := OpenFunctionField.schemeTranscendenceDimension_openImmersion u.left W.toOver.hom
  rw [Over.w u] at hu
  let j := movingCubicRegularInclusion q hJ
  let Z := cubicFamilyAlgebraicOver (coefficients q.rows q.2)
  let : IsIntegral (cubicDivisorScheme (coefficients q.rows q.2)) := inferInstanceAs (IsIntegral Z.left)
  have hj := OpenFunctionField.schemeTranscendenceDimension_openImmersion j.left Z.hom
  rw [Over.w j] at hj
  exact W.complexDimension_eq_transcendenceDimension.trans
    (hu.symm.trans (hj.trans (cubicDivisor_transcendenceDimension _)))

#print axioms schemeOpen_dense_of_complexPoints_dense
#print axioms schemeOpen_dense_of_complexPoint_closures
#print axioms schemeOpen_dense_of_local_openMap_charts
#print axioms isIntegral_of_smooth_dense_open
#print axioms cubicCompactModel_dimension

end
end MumfordUpstream.CubicAmbientTopology
