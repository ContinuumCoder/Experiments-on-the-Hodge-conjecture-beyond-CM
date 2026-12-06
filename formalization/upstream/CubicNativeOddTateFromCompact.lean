import MumfordUpstream.CubicCompactInteriorOddTate
import MumfordUpstream.CubicCompactInteriorClasses

/-! The Tate conclusion on an equivariant compact model gives the intrinsic cubic Tate condition. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set
open Mumford (rationalOddPart oddRestrictionQuotient)
open Mumford.Betti Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream.ProjectiveBettiPure MumfordUpstream.PureHodgeTransport
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev res {X Y : CS} (f : X ⟶ Y) := (schemeBettiMap Q 4 f).hom

/-- Tate type of the projective odd restriction quotient implies Tate
type of the intrinsic odd intersection classes for the same cubic. -/
theorem cubicNativeOddTate_of_compactOddRestriction (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2))
    (W : Variety) (hW : W.complexDimension = 4) (u : movingCubicRegularOver q hJ ⟶ W.toOver)
    [IsOpenImmersion u.left] [Nonempty (movingCubicRegularOver q hJ).left]
    (d : W.toOver ⟶ W.toOver) (hs : u ≫ d = movingCubicRegularAlgebraicSign q hJ ≫ u)
    (loc : ProjectiveBoundaryLocalizationDegreeFive) (P : PurePolarization (projectiveBettiPure W 4 (by decide)))
    (hTate : (W.rationalHodgeClasses 2).map (oddRestrictionQuotient (res d) (res u)) = ⊤) :
    CubicNativeOddTate q := by
  obtain ⟨G,hG,hLift⟩ := exists_cubicCompactInteriorPure q hJ loc W hW u P
  intro hJ'
  refine ⟨W,u,G,hW,inferInstance,hG,?_⟩
  intro x hx
  let r := res u
  let s := res d
  let t := res (movingCubicRegularAlgebraicSign q hJ)
  let J := (cubicIH4ToAlgebraicRegularBetti q hJ).hom
  let F := oddRestrictionQuotient s r
  have hComm : r.comp s = t.comp r := by
    have h := congrArg (fun a => (schemeBettiFunctor Q 4).map a.op) hs
    rw [op_comp,op_comp,Functor.map_comp,Functor.map_comp] at h
    exact congrArg ModuleCat.Hom.hom h
  have hX : t (J x) = -J x := by
    have hAction : schemeComplexPointsFunctor.map (movingCubicRegularAlgebraicSign q hJ) =
        (TopCat.isoOfHomeo (movingCubicRegularSignHomeomorph q hJ)).hom := by
      apply TopCat.ext
      exact congrFun (movingCubicRegularAlgebraicSign_points q hJ)
    have h := cubicIH4ToAlgebraicRegularBetti_sign q hJ x
    rw [← hAction,hx,map_neg] at h
    exact h.symm
  have hxR : J x ∈ (openInteriorSubspace W u).map r := by
    rw [← cubicIH4ToAlgebraicRegularBetti_range_eq_compactInterior q hJ W u]
    exact LinearMap.mem_range_self J x
  obtain ⟨a,ha,he⟩ := hxR
  have hF : (F a).val = J x := by
    have hC : r (s a) = t (r a) := DFunLike.congr_fun hComm a
    change r ((2 : ℚ)⁻¹ • (a - s a)) = J x
    rw [map_smul,map_sub,hC,he,hX,sub_neg_eq_add,← two_smul ℚ (J x),smul_smul]
    norm_num
  have hM : F a ∈ (W.rationalHodgeClasses 2).map F := hTate.symm ▸ Submodule.mem_top
  obtain ⟨b,hb,hEq⟩ := hM
  apply (cubicInteriorHodgeRealization_hodgeClass_iff q hJ W u hG hLift x).mpr
  refine ⟨rationalOddPart s b, ?_, (congrArg Subtype.val hEq).trans hF⟩
  have hsb : s b ∈ W.rationalHodgeClasses 2 := by
    rw [← projectiveBettiPure_hodgeClasses_two] at hb ⊢
    change (1 : ℂ) ⊗ₜ[ℚ] s b ∈ (projectiveBettiPure W 4 (by decide)).piece 2 2
    rw [← LinearMap.baseChange_tmul]
    exact projectiveBettiPure_pullback_piece d 4 (by decide) 2 2 _ hb
  exact (W.rationalHodgeClasses 2).smul_mem _ ((W.rationalHodgeClasses 2).sub_mem hb hsb)

#print axioms cubicNativeOddTate_of_compactOddRestriction

end
end MumfordUpstream.CubicAmbientTopology
