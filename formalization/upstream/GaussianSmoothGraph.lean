import MumfordUpstream.GaussianCompactGraphProjective
import OAI.AlgebraicGeometry.Resolution.Blowups.Strong

/-! A smooth projective model of the original ordered Gaussian graph. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open Mumford.Cubic MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped AlgebraicGeometry

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- The proper ordered graph has an integral smooth projective
resolution through which the original marked affine open embeds.
The resolution preserves the two literal projections on that open. -/
theorem exists_gaussianSmoothGraph :
    ∃ (R : Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety)
        (π : R.toOver ⟶ gaussianCompactGraph p hp)
        (j : affineSchemeOver ℂ (OrderedAffineRing p) ⟶ R.toOver),
      IsProper π.left ∧ IsOpenImmersion j.left ∧
        j ≫ π = gaussianAffineGraphOpen p hp := by
  let X := gaussianCompactGraph p hp
  let U := affineSchemeOver ℂ (OrderedAffineRing p)
  let f := X.hom
  let u := gaussianAffineGraphOpen p hp
  let : IsIntegral X.left := gaussianCompactGraph_isIntegral p hp
  let : IsOpenImmersion u.left := gaussianAffineGraphOpen_isOpenImmersion p hp
  obtain ⟨P⟩ := gaussianCompactGraph_projective p hp
  let : LocallyOfFinitePresentation f := P.locallyOfFinitePresentation
  obtain ⟨R, π, hπ, hProper, _, hIso⟩ :=
    Resolution.Blowups.Strong.Construction.resolution_of_singularities X.left f P
  let q := π ∣_ f.smoothLocus
  let : IsIso q := hIso
  let i := f.smoothLocus.ι
  let k := (π ⁻¹ᵁ f.smoothLocus).ι
  let : Smooth (u.left ≫ f) := u.w.symm ▸ gaussianOrderedAffine_smooth p
  have hRange : range u.left ⊆ range i := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ u.left ⁻¹ᵁ f.smoothLocus := by
      rw [u.left.preimage_smoothLocus_eq f, Scheme.Hom.smoothLocus_eq_top (u.left ≫ f)]
      trivial
    exact ⟨⟨u.left x, hx⟩, rfl⟩
  let v := IsOpenImmersion.lift i u.left hRange
  have hv : v ≫ i = u.left := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (v ≫ i) := hv.symm ▸ inferInstance
  let : IsOpenImmersion v := IsOpenImmersion.of_comp v i
  let j := v ≫ inv q ≫ k
  have hq : q ≫ i = k ≫ π := morphismRestrict_ι π f.smoothLocus
  have hj : j ≫ π = u.left := by
    change (v ≫ inv q ≫ k) ≫ π = _
    rw [Category.assoc, Category.assoc, ← hq, IsIso.inv_hom_id_assoc, hv]
  let π' : R.toOver ⟶ X := Over.homMk π hπ
  let j' : U ⟶ R.toOver := Over.homMk j (by
    change j ≫ R.structureMap = _
    rw [← hπ, ← Category.assoc, hj]
    exact u.w)
  refine ⟨R, π', j', hProper, ?_, ?_⟩
  · change IsOpenImmersion j
    dsimp only [j]
    infer_instance
  · exact Over.OverMorphism.ext hj

/-- The same smooth projective model carries the original parameter and
product maps, and both boundary fibres have marked image. -/
theorem exists_gaussianSmoothGraph_boundary :
    ∃ (R : Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety)
        (a : R.toOver ⟶ gaussianCompactProductScheme p hp)
        (φ : R.toOver ⟶ compactPeriodParameterLine)
        (j : affineSchemeOver ℂ (OrderedAffineRing p) ⟶ R.toOver),
      IsProper a.left ∧ IsProper φ.left ∧ IsOpenImmersion j.left ∧
        j ≫ a = gaussianOrderedAffineChartOpen p hp ∧
        j ≫ φ = gaussianOrderedAffineParameter p ∧
        ∀ x : schemeComplexPoints R.toOver,
          (schemeComplexPoints.map φ x = finiteParameterPoint 0 ∨
            schemeComplexPoints.map φ x = reciprocalParameterPoint 0) →
          gaussianCompactProductPoint p hp (schemeComplexPoints.map a x) ∉ range (compactOrderedInclusion p hp) := by
  obtain ⟨R, π, j, hπ, hj, h⟩ := exists_gaussianSmoothGraph p hp
  let a := gaussianCompactGraphToProduct p hp
  let φ := gaussianCompactGraphParameter p hp
  let : IsProper π.left := hπ
  let : IsProper a.left := gaussianCompactGraphToProduct_isProper p hp
  let : IsProper φ.left := gaussianCompactGraphParameter_isProper p hp
  refine ⟨R, π ≫ a, π ≫ φ, j, ?_, ?_, hj, ?_, ?_, ?_⟩
  · change IsProper (π.left ≫ a.left)
    infer_instance
  · change IsProper (π.left ≫ φ.left)
    infer_instance
  · rw [← Category.assoc, h]
    exact gaussianAffineGraphOpen_toProduct p hp
  · rw [← Category.assoc, h]
    exact gaussianAffineGraphOpen_parameter p hp
  · intro x hx
    rw [schemeComplexPoints.map_comp] at hx ⊢
    exact gaussianCompactGraph_boundary p hp _ hx

#print axioms exists_gaussianSmoothGraph
#print axioms exists_gaussianSmoothGraph_boundary

end

end MumfordUpstream.GaussianAuxiliaryCurves
