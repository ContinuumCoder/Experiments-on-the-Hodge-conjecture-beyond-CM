import MumfordUpstream.IntegralAffineAnalyticPaths
import OAI.AlgebraicGeometry.Foundations.Scheme.AffineSectionFiniteType
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemeAffineCover

/-! The analytification of a nonempty algebraic open in an integral
complex scheme locally of finite type is path connected. -/

namespace MumfordUpstream.IntegralComplexAnalyticOpenPaths

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open MumfordUpstream.IntegralAffineAnalyticPaths

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev CS := Over ProjectiveSpace.complexBase

private theorem joined_of_mem_affine_open (X : CS) [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (U : X.left.Opens) (hU : IsAffineOpen U) {x y : schemeComplexPoints X}
    (hx : schemeComplexPoints.underlying x ∈ U) (hy : schemeComplexPoints.underlying y ∈ U) : Joined x y := by
  let A := schemeComplexPoints.affineOpenAlgebra X U
  let _ : Algebra.FiniteType ℂ A := AffineSectionFiniteType.specSectionScalarAlgebra_finiteType X.hom U hU
  let _ : Nonempty U := ⟨⟨schemeComplexPoints.underlying x,hx⟩⟩
  let _ : IsDomain A := by
    change IsDomain Γ(X.left, U)
    infer_instance
  let j := schemeComplexPoints.affineOpenPointMap X U hU
  obtain ⟨p, hp⟩ : x ∈ range j := by
    rw [schemeComplexPoints.range_affineOpenPointMap]
    exact hx
  obtain ⟨q, hq⟩ : y ∈ range j := by
    rw [schemeComplexPoints.range_affineOpenPointMap]
    exact hy
  let _ := integralAffine_analyticPathConnected A
  let _ := (affineSchemePointHomeomorph A).symm.pathConnectedSpace
  rw [← hp, ← hq]
  exact (show Joined p q from ⟨PathConnectedSpace.somePath p q⟩).map
    (schemeComplexPoints.isOpenEmbedding_affineOpenPointMap X U hU).continuous

theorem integralComplexPoints_pathConnected (X : CS) [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (h : Nonempty (schemeComplexPoints X)) : PathConnectedSpace (schemeComplexPoints X) := by
  refine { nonempty := h, joined := ?_ }
  intro x y
  obtain ⟨U, hU, a, ha⟩ := schemeComplexPoints.exists_affineOpenPoint_lift X x
  obtain ⟨V, hV, b, hb⟩ := schemeComplexPoints.exists_affineOpenPoint_lift X y
  have hx : schemeComplexPoints.underlying x ∈ U := by
    change x ∈ schemeComplexPoints.underlying ⁻¹' (U : Set X.left)
    rw [← schemeComplexPoints.range_affineOpenPointMap X U hU]
    exact ⟨a,ha⟩
  have hy : schemeComplexPoints.underlying y ∈ V := by
    change y ∈ schemeComplexPoints.underlying ⁻¹' (V : Set X.left)
    rw [← schemeComplexPoints.range_affineOpenPointMap X V hV]
    exact ⟨b,hb⟩
  have hI : IsPreirreducible (univ : Set X.left) := PreirreducibleSpace.isPreirreducible_univ
  obtain ⟨w, _, hwU, hwV⟩ := hI U V U.isOpen V.isOpen
    ⟨_,mem_univ _,hx⟩ ⟨_,mem_univ _,hy⟩
  let _ : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hD : Dense (closedPoints X.left) := dense_iff_closure_eq.mpr closure_closedPoints
  obtain ⟨z, hzV, hz⟩ := hD.inter_open_nonempty ((U : Set X.left) ∩ V)
    (U.isOpen.inter V.isOpen) ⟨w,hwU,hwV⟩
  let p : schemeComplexPoints X := Over.homMk (pointOfClosedPoint X.hom z hz)
    (pointOfClosedPoint_comp X.hom z hz)
  have hp : schemeComplexPoints.underlying p = z := pointOfClosedPoint_apply X.hom z hz _
  exact (joined_of_mem_affine_open X U hU hx (hp.symm ▸ hzV.1)).trans
    (joined_of_mem_affine_open X V hV (hp.symm ▸ hzV.2) hy)

theorem integralComplexAnalyticOpen_pathConnected (X : CS) (hI : IsIntegral X.left)
    (hFT : LocallyOfFiniteType X.hom) (U : X.left.Opens)
    (hU : Nonempty (schemeAnalyticOpen X U)) : PathConnectedSpace (schemeAnalyticOpen X U) := by
  let _ : IsIntegral X.left := hI
  let _ : LocallyOfFiniteType X.hom := hFT
  let E := openSchemePointHomeomorph X U
  obtain ⟨x⟩ := hU
  let a := E.symm x
  let Y := openSchemeOver X U
  let _ : Nonempty Y.left := ⟨schemeComplexPoints.underlying a⟩
  let _ : IsIntegral Y.left := isIntegral_of_isOpenImmersion U.ι
  let _ : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.hom))
  let _ : PathConnectedSpace (schemeComplexPoints Y) := integralComplexPoints_pathConnected Y ⟨a⟩
  exact E.pathConnectedSpace

#print axioms integralComplexAnalyticOpen_pathConnected

end

end MumfordUpstream.IntegralComplexAnalyticOpenPaths
