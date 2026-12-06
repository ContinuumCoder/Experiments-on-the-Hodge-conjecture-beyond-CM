import MumfordUpstream.AffineChartNormalVector
import OAI.Geometry.ComplexTorus.RiemannProjectivity.SubmersionCoordinatesExists

/-! A transverse regular algebraic equation is the second coordinate of
a local holomorphic product chart, with its literal scaling retained. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Affine
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.Geometry.ComplexTorus.RiemannProjectivity
open scoped ContDiff TensorProduct Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {A ι : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A]

private abbrev dim (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] :=
  SmoothDomainDimension.Algebraic.genericDifferentialRank ℂ A
private abbrev V (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] := Fin (dim A) → ℂ
private abbrev Point (A : Type) [CommRing A] [Algebra ℂ A] := AffineComplexPoints.affineComplexPoints A

private theorem holomorphicSubmersionCoordinates {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {G : V → ℂ} {U : Set V} (hU : IsOpen U) (hG : DifferentiableOn ℂ G U)
    {x : V} (hx : x ∈ U) (d : V →L[ℂ] ℂ) (hder : HasFDerivAt G d x) (hd : Function.Surjective d) :
    ∃ q : OpenPartialHomeomorph V (ℂ × d.ker), x ∈ q.source ∧ q.source ⊆ U ∧
      (∀ v, (q v).1 = G v) ∧ DifferentiableOn ℂ q q.source ∧ DifferentiableOn ℂ q.symm q.target := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  have hf := HolomorphicRegularityAt.Constructions.HolomorphicRegularity.contDiffAt_one_of_differentiableOn hU hG hx
  have hs : HasStrictFDerivAt G d x := hf.hasStrictFDerivAt' hder (by norm_num)
  let hk := d.ker_closedComplemented_of_finiteDimensional_range
  let φ := hs.implicitFunctionDataOfComplemented G d (LinearMap.range_eq_top.mpr hd) hk
  have hφ : DifferentiableOn ℂ φ.prodFun U := hG.prodMk
    (((Classical.choose hk).differentiable.comp (differentiable_id.sub_const x)).differentiableOn)
  have hφbij : Function.Bijective (fderiv ℂ φ.prodFun x) := by
    change Function.Bijective (fderiv ℂ φ.prodFun φ.pt)
    rw [φ.hasStrictFDerivAt.hasFDerivAt.fderiv]
    exact (φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv
      φ.range_leftDeriv φ.range_rightDeriv φ.isCompl_ker).bijective
  obtain ⟨q, hqx, hqφ, hqi⟩ := FiniteBranchesAt.Constructions.FiniteBranches.holomorphic_local_inverse hU hφ hx hφbij
  refine ⟨q.restrOpen U hU, ⟨hqx, hx⟩, fun _ hz => hz.2, ?_, ?_, hqi.mono (fun _ hz => hz.1)⟩
  · intro v
    change (q v).1 = G v
    rw [congrFun hqφ v]
    rfl
  · change DifferentiableOn ℂ q _
    rw [hqφ]
    exact hφ.mono (fun _ hz => hz.2)

theorem affineChart_normalDerivative_surjective
    (e : OpenPartialHomeomorph (Point A) (V A))
    (he : e ∈ OAI.AlgebraicGeometry.ComplexPoints.Analytic.SmoothSchemeManifold.affineRegularAtlas A (dim A))
    (x : Point A) (hx : x ∈ e.source) (g : A) (b : Module.Basis ι A Ω[A⁄ℂ]) (j : ι)
    (hg : D ℂ A g = b j) : Function.Surjective (fderiv ℂ (fun z => e.symm z g) (e x)) := by
  let : Algebra A ℂ := x.toRingHom.toAlgebra
  let B := b.baseChange ℂ
  have h₁ : (1 : ℂ) ⊗ₜ[A] D ℂ A g ≠ 0 := by
    rw [hg]
    simpa only [B,Module.Basis.baseChange_apply] using B.ne_zero j
  let L := ChartCotangentRealization.affineChartCotangentRealization e he x hx
  let f := fderiv ℂ (fun z => e.symm z g) (e x)
  have hL : Function.Injective L :=
    (ChartCotangentRealization.affineChartCotangentRealization_bijective e he x hx).1
  have hf : f.toLinearMap ≠ 0 := by
    intro h
    apply h₁
    apply hL
    rw [map_zero]
    exact (ChartCotangentRealization.affineChartCotangentRealization_D e he x hx g).trans h
  obtain ⟨w,hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  intro c
  refine ⟨(c / f w) • w,?_⟩
  change f ((c / f w) • w) = c
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ c hw]

/-- Actual normal coordinates in any regular affine chart containing the
point. The vanishing of the second coordinate is the original divisor
equation, with no renormalization by a unit. -/
theorem exists_affineChart_normalCoordinates
    (e : OpenPartialHomeomorph (Point A) (V A))
    (he : e ∈ OAI.AlgebraicGeometry.ComplexPoints.Analytic.SmoothSchemeManifold.affineRegularAtlas A (dim A))
    (x : Point A) (hx : x ∈ e.source) (g : A) (b : Module.Basis ι A Ω[A⁄ℂ]) (j : ι)
    (hg : D ℂ A g = b j) :
    let G : V A → ℂ := fun z => e.symm z g
    let d := fderiv ℂ G (e x)
    ∃ q : OpenPartialHomeomorph (V A) (d.ker × ℂ), e x ∈ q.source ∧ q.source ⊆ e.target ∧
      (∀ v, (q v).2 = G v) ∧ DifferentiableOn ℂ q q.source ∧ DifferentiableOn ℂ q.symm q.target := by
  intro G d
  have hG : DifferentiableOn ℂ G e.target := (he.1 g).differentiableOn (by simp)
  have hder : HasFDerivAt G d (e x) :=
    (hG.differentiableAt (e.open_target.mem_nhds (e.map_source hx))).hasFDerivAt
  obtain ⟨q,hqx,hqS,hGq,hF,hI⟩ := holomorphicSubmersionCoordinates e.open_target hG
    (e.map_source hx) d hder (affineChart_normalDerivative_surjective e he x hx g b j hg)
  let swap := (ContinuousLinearEquiv.prodComm ℂ ℂ d.ker).toHomeomorph.toOpenPartialHomeomorph
  let Q := q.trans swap
  have hQS : Q.source = q.source := by
    ext v
    simp [Q,swap]
  have hQT : ∀ v ∈ Q.target, (v.2,v.1) ∈ q.target := by
    intro v hv
    change v ∈ (q.trans swap).target at hv
    rw [OpenPartialHomeomorph.trans_target] at hv
    exact hv.2
  refine ⟨Q, hQS.symm ▸ hqx, hQS.symm ▸ hqS, hGq,?_,?_⟩
  · intro v hv
    have hDiff := hF.differentiableAt (q.open_source.mem_nhds (hQS ▸ hv))
    exact ((ContinuousLinearEquiv.prodComm ℂ ℂ d.ker).differentiableAt.comp v hDiff).differentiableWithinAt
  · intro v hv
    have hi := hI.differentiableAt (q.open_target.mem_nhds (hQT v hv))
    exact (hi.comp v (ContinuousLinearEquiv.prodComm ℂ d.ker ℂ).differentiableAt).differentiableWithinAt

#print axioms affineChart_normalDerivative_surjective
#print axioms exists_affineChart_normalCoordinates

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
