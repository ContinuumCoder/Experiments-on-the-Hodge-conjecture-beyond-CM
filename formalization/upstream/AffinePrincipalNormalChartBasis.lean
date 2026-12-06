import MumfordUpstream.AffinePrincipalComplementPoints
import MumfordUpstream.NativeAffinePrincipalNormalChart
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The normalized affine charts form an analytic neighborhood basis,
with the expected horizontal dimension and actual punctured complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.SmoothAffineGlobalCoordinates.Constructions.Spec
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

variable (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A] (g : A)
  [IsDomain (Mumford.Cubic.hypersurfaceRing g)]
  {ι : Type} [Fintype ι] (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (hNormal : D ℂ A g = b i)

private abbrev X := AffineComplexPoints.affineSchemeOver ℂ A
private abbrev E := Fin (genericDifferentialRank ℂ A) → ℂ
private abbrev E₀ := RegularSmoothness.NativeModel (X A)
private abbrev P := schemeComplexPoints (X A)
private abbrev J := affinePrincipalComplementInclusion A g

include hNormal in
theorem affinePrincipalNormalKernel_finrank (d : E A →L[ℂ] ℂ) (hd : Function.Surjective d) :
    Module.finrank ℂ d.ker = genericDifferentialRank ℂ (Mumford.Cubic.hypersurfaceRing g) := by
  have hr := d.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hd,
    (Submodule.topEquiv : (⊤ : Submodule ℂ ℂ) ≃ₗ[ℂ] ℂ).finrank_eq,Module.finrank_self] at hr
  change 1 + Module.finrank ℂ d.ker = Module.finrank ℂ (E A) at hr
  rw [Module.finrank_fin_fun] at hr
  have hb := affinePrincipalDivisor_genericDifferentialRank A g b i hNormal
  omega

include hNormal in
theorem exists_affinePrincipalNormalChart_in (V : Opens (P A)) (x : P A) (hx : x ∈ V) :
    ∃ d : E A →L[ℂ] ℂ,
    ∃ Q : OpenPartialHomeomorph (P A) (d.ker × ℂ),
      x ∈ Q.source ∧ Q.source ⊆ V ∧
      (∀ y ∈ Q.source, (Q y).2 = RegularFunctions.globalEvaluation y (affineTopEquation A g)) ∧
      (∀ y ∈ Q.source, (Q y).2 ≠ 0 ↔ y ∈ Set.range (schemeComplexPoints.map (J A g))) ∧
      ContMDiffOn 𝓘(ℂ,E₀ A) 𝓘(ℂ,d.ker × ℂ) ω Q Q.source ∧
      ContMDiffOn 𝓘(ℂ,d.ker × ℂ) 𝓘(ℂ,E₀ A) ω Q.symm Q.target ∧
      Module.finrank ℂ d.ker = genericDifferentialRank ℂ (Mumford.Cubic.hypersurfaceRing g) := by
  obtain ⟨d,hd,Q,hxQ,hE,hQ,hQ'⟩ := exists_nativeAffinePrincipal_analyticNormalChart A b i g hNormal x
  let W := Q.restrOpen V V.isOpen
  have hW : W.source = Q.source ∩ V := Q.restrOpen_source V V.isOpen
  have hT : W.target ⊆ Q.target := fun _ hw => hw.1
  refine ⟨d,W,?_,?_,?_,?_,?_,?_,affinePrincipalNormalKernel_finrank A g b i hNormal d hd⟩
  · rw [hW]
    exact ⟨hxQ,hx⟩
  · rw [hW]
    exact Set.inter_subset_right
  · intro y hy
    rw [hW] at hy
    exact hE y hy.1
  · intro y hy
    rw [hW] at hy
    change (Q y).2 ≠ 0 ↔ _
    exact (congrArg (· ≠ 0) (hE y hy.1)).to_iff.trans
      (affinePrincipalComplement_point_mem_range_iff A g y).symm
  · change ContMDiffOn 𝓘(ℂ,E₀ A) 𝓘(ℂ,d.ker × ℂ) ω Q W.source
    rw [hW]
    exact hQ.mono Set.inter_subset_left
  · exact hQ'.mono hT

#print axioms exists_affinePrincipalNormalChart_in

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
