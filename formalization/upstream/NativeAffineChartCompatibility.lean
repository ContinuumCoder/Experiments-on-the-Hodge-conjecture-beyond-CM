import OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps

/-! Regular coordinates on any affine open are compatible with the
native analytic atlas, independently of the chosen affine presentation. -/

namespace MumfordUpstream.NativeAffineChartCompatibility

open CategoryTheory AlgebraicGeometry ChartedSpace Set
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeManifold
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

variable {X : CS} (A B : CommAlgCat ℂ)
  (i : affineSchemeOver ℂ A ⟶ X) (j : affineSchemeOver ℂ B ⟶ X)
  [IsOpenImmersion i.left] [IsOpenImmersion j.left]

theorem affineChart_transition {n : ℕ}
    (e : OpenPartialHomeomorph (affineComplexPoints A) (Fin n → ℂ))
    (f : OpenPartialHomeomorph (affineComplexPoints B) (Fin n → ℂ))
    (he : e ∈ SmoothSchemeManifold.affineRegularAtlas A n)
    (hf : f ∈ SmoothSchemeManifold.affineRegularAtlas B n) :
    let c := SmoothSchemeManifold.affineChartOnScheme A i e
    let d := SmoothSchemeManifold.affineChartOnScheme B j f
    ContDiffOn ℂ ω (c.symm.trans d) (c.symm.trans d).source := by
  let c := SmoothSchemeManifold.affineChartOnScheme A i e
  let d := SmoothSchemeManifold.affineChartOnScheme B j f
  change ContDiffOn ℂ ω (fun z => d (c.symm z)) (c.target ∩ c.symm ⁻¹' d.source)
  exact contDiffOn_affineMap_regularCharts A B i j e f he hf

variable [IsIntegral X.left] [Smooth X.hom]

private abbrev dimension (X : CS) [IsIntegral X.left] :=
  OAI.AlgebraicGeometry.Betti.AffineDimension.Realization.functionFieldDifferentialDimension X.hom

local instance (X : CS) [IsIntegral X.left] [Smooth X.hom] :
    ChartedSpace (Fin (dimension X) → ℂ) (schemeComplexPoints X) :=
  nativeSmoothSchemeChartedSpace X

/-- Any regular affine chart on a genuine affine open belongs to the
maximal native complex atlas. -/
theorem affineChart_mem_maximalAtlas
    (e : OpenPartialHomeomorph (affineComplexPoints A) (Fin (dimension X) → ℂ))
    (he : e ∈ SmoothSchemeManifold.affineRegularAtlas A (dimension X)) :
    SmoothSchemeManifold.affineChartOnScheme A i e ∈ IsManifold.maximalAtlas
      𝓘(ℂ, Fin (dimension X) → ℂ) 1 (schemeComplexPoints X) := by
  let c := SmoothSchemeManifold.affineChartOnScheme A i e
  intro d hd
  change d ∈ schemeRegularAtlas X (dimension X) at hd
  obtain ⟨V,hV,f,hf,rfl⟩ := hd
  let B := schemeComplexPoints.affineOpenAlgebra X V
  let j := schemeComplexPoints.affineOpenSchemeMap X V hV
  let d := SmoothSchemeManifold.affineChartOnScheme B j f
  have h₁ : ContDiffOn ℂ 1 (c.symm.trans d) (c.symm.trans d).source :=
    (affineChart_transition A B i j e f he hf).of_le (by simp)
  have h₂ : ContDiffOn ℂ 1 (d.symm.trans c) (d.symm.trans c).source :=
    (affineChart_transition B A j i f e hf he).of_le (by simp)
  change c.symm.trans d ∈ contDiffGroupoid 1 𝓘(ℂ, Fin (dimension X) → ℂ) ∧
    d.symm.trans c ∈ contDiffGroupoid 1 𝓘(ℂ, Fin (dimension X) → ℂ)
  constructor <;>
    simp only [contDiffGroupoid,mem_groupoid_of_pregroupoid,contDiffPregroupoid,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,
      Set.preimage_id,Set.range_id,Set.inter_univ,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  · exact ⟨h₁,h₂⟩
  · exact ⟨h₂,h₁⟩

#print axioms affineChart_mem_maximalAtlas

end
end MumfordUpstream.NativeAffineChartCompatibility
