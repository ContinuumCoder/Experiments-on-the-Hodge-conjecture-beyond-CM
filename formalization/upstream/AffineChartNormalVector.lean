import OAI.AlgebraicGeometry.Comparison.Betti.Affine.ChartCotangentRealization
import OAI.AlgebraicGeometry.Comparison.Betti.Affine.ChartFormEvaluation
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! A regular equation that occurs in a Kähler frame provides a
unit transverse vector in the actual analytic regular chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Affine
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

attribute [local instance] Smooth.SymbolPointwise.tangentNormedGroup
  Smooth.SymbolPointwise.tangentNormedSpace

variable {A ι : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A]

private abbrev dim (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] :=
  SmoothDomainDimension.Algebraic.genericDifferentialRank ℂ A
private abbrev V (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] := Fin (dim A) → ℂ
private abbrev Point (A : Type) [CommRing A] [Algebra ℂ A] := AffineComplexPoints.affineComplexPoints A
private abbrev T (e : OpenPartialHomeomorph (Point A) (V A)) := ChartEquiv.chartTargetOpen e

/-- The derivative of the chosen algebraic normal equation has
value one on an actual complex normal vector at the chart point. -/
theorem exists_affineChart_unitNormalVector
    (e : OpenPartialHomeomorph (Point A) (V A))
    (he : e ∈ OAI.AlgebraicGeometry.ComplexPoints.Analytic.SmoothSchemeManifold.affineRegularAtlas A (dim A))
    (x : Point A) (hx : x ∈ e.source) (g : A) (b : Module.Basis ι A Ω[A⁄ℂ]) (j : ι)
    (hg : D ℂ A g = b j) :
    let y : T e := ⟨e x,e.map_source hx⟩
    ∃ n : TangentSpace 𝓘(ℝ,V A) y,
      Smooth.SymbolPointwise.functionCovector
        (ChartFormEvaluation.affineChartContinuousEvaluation e he)
        (ChartFormEvaluation.affineChartEvaluation_realSmooth e he) g y (fun _ => n) = 1 := by
  letI : Algebra A ℂ := x.toRingHom.toAlgebra
  let B := b.baseChange ℂ
  have h₁ : (1 : ℂ) ⊗ₜ[A] D ℂ A g ≠ 0 := by
    rw [hg]
    simpa only [B,Module.Basis.baseChange_apply] using B.ne_zero j
  let L := ChartCotangentRealization.affineChartCotangentRealization e he x hx
  have hL : Function.Injective L :=
    (ChartCotangentRealization.affineChartCotangentRealization_bijective e he x hx).1
  let f : Module.Dual ℂ (V A) :=
    (fderiv ℂ (fun z => e.symm z g) (e x)).toLinearMap
  have hf : f ≠ 0 := by
    intro h
    apply h₁
    apply hL
    rw [map_zero]
    exact (ChartCotangentRealization.affineChartCotangentRealization_D e he x hx g).trans h
  have hne : ∃ v : V A, f v ≠ 0 := by
    by_contra! h
    apply hf
    apply LinearMap.ext
    intro v
    exact h v
  obtain ⟨v,hv⟩ := hne
  let w := (f v)⁻¹ • v
  let y : T e := ⟨e x,e.map_source hx⟩
  refine ⟨(OpenEquivalence.openTangentEquiv y).symm w,?_⟩
  rw [ChartFormEvaluation.affineChartFunctionCovector_apply e he g y w]
  change f w = 1
  rw [show w = (f v)⁻¹ • v by rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ hv]

#print axioms exists_affineChart_unitNormalVector

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
