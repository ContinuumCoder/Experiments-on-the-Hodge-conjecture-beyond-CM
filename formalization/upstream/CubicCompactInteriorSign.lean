import MumfordUpstream.CubicCompactInteriorPure

/-! The geometric sign preserves the intrinsic cubic Hodge pieces. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Opposite Set
open Mumford.Betti Mumford.CubicPlaneConfiguration
open MumfordUpstream.CompactWeightFourQuotient MumfordUpstream.ProjectiveBettiPure
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev Q := ModuleCat.of ℚ ℚ

/-- An algebraic equivariant compactification makes the action on the
interior intersection group a morphism of its native pure structure. -/
theorem cubicInteriorHodgeRealization_signPreservesHodge (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
      range (movingSectionAmbientPoint q.rows q.2))
    (W : Variety) (u : movingCubicRegularOver q hJ ⟶ W.toOver) (d : W.toOver ⟶ W.toOver)
    (hd : u ≫ d = movingCubicRegularAlgebraicSign q hJ ≫ u)
    {G : Pure (cubicFamilyIntersectionCohomology q 4) 4}
    (hG : CubicInteriorHodgeRealization q hJ W u G)
    (i : ℕ × ℕ) {x : ℂ ⊗[ℚ] cubicFamilyIntersectionCohomology q 4}
    (hx : x ∈ G.piece i.1 i.2) :
    ((cubicFamilyIH4Sign q).toLinearMap.baseChange ℂ) x ∈ G.piece i.1 i.2 := by
  let s := movingCubicRegularAlgebraicSign q hJ
  let t := (schemeBettiMap Q 4 s).hom
  let r := (schemeBettiMap Q 4 u).hom
  let d₄ := pullback d 4
  let J := (cubicIH4ToAlgebraicRegularBetti q hJ).hom
  let σ := (cubicFamilyIH4Sign q).toLinearMap
  have hr : r.comp d₄ = t.comp r := by
    have he := congrArg (fun a => (schemeBettiFunctor Q 4).map a.op) hd
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at he
    exact congrArg ModuleCat.Hom.hom he
  have hJSign : J.comp σ = t.comp J := by
    have hs : schemeComplexPointsFunctor.map s =
        (TopCat.isoOfHomeo (movingCubicRegularSignHomeomorph q hJ) :
          schemePointSpace (movingCubicRegularOver q hJ) ≅ schemePointSpace (movingCubicRegularOver q hJ)).hom := by
      apply TopCat.ext
      exact congrFun (movingCubicRegularAlgebraicSign_points q hJ)
    ext y
    have he := cubicIH4ToAlgebraicRegularBetti_sign q hJ y
    rw [← hs] at he
    exact he
  have hRC := congrArg (LinearMap.baseChange ℂ) hr
  have hJC := congrArg (LinearMap.baseChange ℂ) hJSign
  simp only [LinearMap.baseChange_comp] at hRC hJC
  let : Module.Free ℚ ℂ := Module.Free.of_divisionRing ℚ ℂ
  let : Module.Flat ℚ ℂ := Module.Flat.of_free
  have hi : Function.Injective (J.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (cubicIH4ToAlgebraicRegularBetti_injective q hJ)
  have h1 : J.baseChange ℂ x ∈ (G.piece i.1 i.2).map (J.baseChange ℂ) := ⟨x,hx,rfl⟩
  rw [hG i] at h1
  obtain ⟨y,hy,hyx⟩ := h1.1
  have h2 : J.baseChange ℂ (σ.baseChange ℂ x) ∈ (G.piece i.1 i.2).map (J.baseChange ℂ) := by
    rw [hG i]
    refine ⟨⟨d₄.baseChange ℂ y,projectiveBettiPure_pullback_piece d 4 (by decide) i.1 i.2 y hy, ?_⟩,
      LinearMap.mem_range_self _ _⟩
    calc
      r.baseChange ℂ (d₄.baseChange ℂ y) = t.baseChange ℂ (r.baseChange ℂ y) := DFunLike.congr_fun hRC y
      _ = t.baseChange ℂ (J.baseChange ℂ x) := congrArg _ hyx
      _ = J.baseChange ℂ (σ.baseChange ℂ x) := (DFunLike.congr_fun hJC x).symm
  obtain ⟨z,hz,hzEq⟩ := h2
  exact hi hzEq ▸ hz

#print axioms cubicInteriorHodgeRealization_signPreservesHodge

end
end MumfordUpstream.CubicAmbientTopology
