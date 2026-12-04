import MumfordUpstream.CubicFamilyRelativePurity
import MumfordUpstream.CubicFamilyHodgeType
import MumfordUpstream.CubicAmbientSeparation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.LocallyContractible

/-! Near each regular point the moving cubic is literally a complex
normal slice. These slices give a contractible neighborhood basis. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Topology Set Filter
open Mumford.Cubic
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientSeparation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev U (q : CubicPlaneParameter) := cubicFamilyRegularTop q
private abbrev e (q : CubicPlaneParameter) : U q → CompactAmbient := fun x => x.val.val

private theorem regularAmbient_isEmbedding (q : CubicPlaneParameter) : IsEmbedding (e q) :=
  IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

private def zeroNormalBallHomeomorph
    {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] (r : ℝ) (hr : 0 < r) :
    {z : Metric.ball (0 : E) r × Metric.ball (0 : F) r // z.2.val = 0} ≃ₜ Metric.ball (0 : E) r where
  toFun z := z.val.1
  invFun x := ⟨(x, ⟨0,Metric.mem_ball_self hr⟩),rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl (Subtype.ext z.property.symm))
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

private def cubicRegularNormalOpen (q : CubicPlaneParameter)
    {E : Type} [NormedAddCommGroup E] {a : CubicFamilyFibre q}
    (N : ImmersionNormalPair E ℂ (cubicFamilyClosedInclusion q) a) : Opens (U q) :=
  ⟨e q ⁻¹' N.neighborhood, N.isOpen_neighborhood.preimage (regularAmbient_isEmbedding q).continuous⟩

/-- The full regular cubic in this normal neighborhood is the whole
open tangent ball. -/
private def cubicRegularNormalHomeomorph (q : CubicPlaneParameter)
    {E : Type} [NormedAddCommGroup E] {a : CubicFamilyFibre q}
    (N : ImmersionNormalPair E ℂ (cubicFamilyClosedInclusion q) a)
    (hReg : N.neighborhood ⊆ cubicFamilyAmbientRegular q) :
    cubicRegularNormalOpen q N ≃ₜ Metric.ball (0 : E) N.radius := by
  let W := cubicRegularNormalOpen q N
  let P := {y : N.neighborhood // y.val ∈ range (cubicFamilyClosedInclusion q)}
  have hCubic (y : P) : y.val.val ∈ cubicAnalyticLocus (coefficients q.rows q.2) := by
    rw [← cubicFamilyClosedInclusion_range q]
    exact y.property
  let invZ (y : P) : CubicFamilyFibre q := ⟨y.val.val,hCubic y⟩
  let invU (y : P) : U q := ⟨invZ y,hReg y.val.property⟩
  have hiZ : Continuous invZ :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk hCubic
  have hiU : Continuous invU := hiZ.subtype_mk (fun y => hReg y.val.property)
  let u : W ≃ₜ P :=
    { toFun := fun x => ⟨⟨e q x.val,x.property⟩,⟨x.val.val,rfl⟩⟩
      invFun := fun y => ⟨invU y,y.val.property⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (Subtype.ext rfl))
      right_inv := fun x => Subtype.ext (Subtype.ext rfl)
      continuous_toFun := (((regularAmbient_isEmbedding q).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := hiU.subtype_mk (fun y => y.val.property) }
  exact u.trans (N.supportHomeomorph.trans (zeroNormalBallHomeomorph _ N.radius_pos))

/-- At every regular point and inside every prescribed neighborhood
there is a contractible open, through the actual cubic normal equation. -/
theorem exists_cubicFamilyRegular_contractible_open
    (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2))
    (x : U q) (V : Set (U q)) (hV : V ∈ 𝓝 x) :
    ∃ W : Opens (U q), x ∈ W ∧ (W : Set (U q)) ⊆ V ∧ ContractibleSpace W := by
  obtain ⟨O,hOV,hO,hxO⟩ := mem_nhds_iff.mp hV
  obtain ⟨A,hA,hAO⟩ := (regularAmbient_isEmbedding q).isInducing.isOpen_iff.mp hO
  have hxA : e q x ∈ A := show x ∈ e q ⁻¹' A from hAO ▸ hxO
  let R : Set CompactAmbient := cubicFamilyAmbientRegular q
  have hxR : e q x ∈ R := x.property
  have hAR : A ∩ R ∈ 𝓝 (e q x) := (hA.inter (cubicFamilyAmbientRegular q).isOpen).mem_nhds ⟨hxA,hxR⟩
  obtain ⟨b,p,i,N,_⟩ := cubicFamilyEquationNormalPair q x.val (fun hz => x.property (hJ hz))
  obtain ⟨M,_,hM⟩ := N.exists_subpair (A ∩ R) hAR
  let W := cubicRegularNormalOpen q M
  have hxW : x ∈ W := M.point_mem_neighborhood
  have hWV : (W : Set (U q)) ⊆ V := by
    intro y hy
    apply hOV
    rw [← hAO]
    exact (hM hy).1
  let H := cubicRegularNormalHomeomorph q M (fun _ hy => (hM hy).2)
  let _ := (convex_ball (0 : {k : ProjectivePatchIndex p // k ≠ i} → ℂ) M.radius).contractibleSpace
    ⟨0,Metric.mem_ball_self M.radius_pos⟩
  exact ⟨W,hxW,hWV,H.contractibleSpace⟩

theorem cubicFamilyRegular_stronglyLocallyContractible
    (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2)) :
    StronglyLocallyContractibleSpace (U q) := by
  refine StronglyLocallyContractibleSpace.of_bases
    (fun x => (show (𝓝 x).HasBasis (fun W : Opens (U q) => x ∈ W ∧ ContractibleSpace W)
      (fun W => (W : Set (U q))) from ⟨fun V => ⟨?_,?_⟩⟩)) (fun _ _ h => h.2)
  · intro h
    obtain ⟨W,hx,hsub,hC⟩ := exists_cubicFamilyRegular_contractible_open q hJ x V h
    exact ⟨W,⟨hx,hC⟩,hsub⟩
  · rintro ⟨W,⟨hx,_⟩,hsub⟩
    exact mem_of_superset (W.isOpen.mem_nhds hx) hsub

#print axioms cubicFamilyRegular_stronglyLocallyContractible

end
end MumfordUpstream.CubicAmbientTopology

