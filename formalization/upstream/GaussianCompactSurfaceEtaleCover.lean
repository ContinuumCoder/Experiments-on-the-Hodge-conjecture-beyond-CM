import MumfordUpstream.GaussianCompactSurfaceCoverPoints
import MumfordUpstream.GaussianRestrictedSchemePoints
import OAI.AlgebraicGeometry.Betti.ProjectiveCohomology

/-! Étaleness of the actual restricted multisection implies the required
analytic finite covering on the same principal parameter open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Polynomial
open Mumford.Betti MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CurveFiniteSurfaceLeray MumfordUpstream.RationalDirectImageOpenBaseChange
open OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev B := compactPeriodParameterLine
private abbrev U (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev S (g : ℂ[X]) := openSchemeOver B (U g)

private theorem principalOpenSmooth (g : ℂ[X]) : Smooth (S g).hom := by
  let j := finiteParameterChartOver.left
  let : IsOpenImmersion j := ProjectiveLine.chartMap_isOpenImmersion ℂ false
  have hRange : Set.range (U g).ι ⊆ Set.range j := by
    rw [Scheme.Opens.range_ι]
    change Set.range (gaussianPrincipalParameterOpen g) ⊆ Set.range j
    rw [gaussianPrincipalParameterOpen_range]
    exact Set.image_subset_range _ _
  let k := IsOpenImmersion.lift j (U g).ι hRange
  have hk : k ≫ j = (U g).ι := IsOpenImmersion.lift_fac _ _ _
  let : IsOpenImmersion (k ≫ j) := hk.symm ▸ inferInstance
  let : IsOpenImmersion k := IsOpenImmersion.of_comp k j
  have hℂ : k ≫ (affineSchemeOver ℂ ℂ[X]).hom = (S g).hom := by
    rw [← finiteParameterChartOver.w]
    change k ≫ (j ≫ B.hom) = (U g).ι ≫ B.hom
    rw [← Category.assoc,hk]
  let : Algebra.Smooth ℂ ℂ[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℂ Unit)
  have hs : Smooth (affineSchemeOver ℂ ℂ[X]).hom := by
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  let : Smooth (affineSchemeOver ℂ ℂ[X]).hom := hs
  exact hℂ ▸ (inferInstance : Smooth (k ≫ (affineSchemeOver ℂ ℂ[X]).hom))

variable {E : Variety} (f : E.toOver ⟶ B) (g : ℂ[X])

private abbrev V : Opens (schemeComplexPointsFunctor.obj B) := gaussianPrincipalAnalyticParameter g
private abbrev q := schemeComplexPointsFunctor.map f
private abbrev W := (Opens.map (q f)).obj (V g)
private abbrev M := openSchemeOver E.toOver (f.left ⁻¹ᵁ U g)

private theorem coverOpen_eq :
    W f g = schemeAnalyticOpen E.toOver (f.left ⁻¹ᵁ U g) := by
  apply Opens.ext
  rw [schemeAnalyticOpen_preimage]
  change schemeComplexPoints.map f ⁻¹' (gaussianPrincipalAnalyticParameter g : Set (schemeComplexPoints B)) = _
  rw [gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen]

private def coverOpenHomeomorph : schemeComplexPoints (M f g) ≃ₜ W f g :=
  (openSchemePointHomeomorph E.toOver (f.left ⁻¹ᵁ U g)).trans
    (Homeomorph.setCongr (congrArg (fun V : Opens (schemeComplexPoints E.toOver) =>
      (V : Set (schemeComplexPoints E.toOver))) (coverOpen_eq f g).symm))

/-- The étale map in the algebraic Hilbert cover gives a local
homeomorphism on exactly the analytic preimage of the chosen base open. -/
theorem analyticRestriction_isLocalHomeomorph
    (hEt : Etale (f.left ∣_ U g)) (hFin : IsFinite f.left) (hN : Nonempty (f.left ⁻¹ᵁ U g)) :
    IsLocalHomeomorph (restrictedMap (q f) (V g)) := by
  let g₀ := restrictedSchemeMap f (U g)
  let : Nonempty (M f g).left := hN
  have hN₀ : Nonempty (S g).left := by
    obtain ⟨x⟩ := hN
    exact ⟨⟨f.left x.val,x.property⟩⟩
  let : Nonempty (S g).left := hN₀
  let : IsIntegral E.toOver.left := E.property
  let : IsIntegral (M f g).left := isIntegral_of_isOpenImmersion (f.left ⁻¹ᵁ U g).ι
  let j := finiteParameterChartOver.left
  let : IsOpenImmersion j := ProjectiveLine.chartMap_isOpenImmersion ℂ false
  have hRange : Set.range (U g).ι ⊆ Set.range j := by
    rw [Scheme.Opens.range_ι]
    change Set.range (gaussianPrincipalParameterOpen g) ⊆ Set.range j
    rw [gaussianPrincipalParameterOpen_range]
    exact Set.image_subset_range _ _
  let k := IsOpenImmersion.lift j (U g).ι hRange
  have hk : k ≫ j = (U g).ι := IsOpenImmersion.lift_fac _ _ _
  let : IsOpenImmersion (k ≫ j) := hk.symm ▸ inferInstance
  let : IsOpenImmersion k := IsOpenImmersion.of_comp k j
  let : IsIntegral (affineSchemeOver ℂ ℂ[X]).left := inferInstanceAs (IsIntegral (Spec (.of ℂ[X])))
  let : IsIntegral (S g).left := isIntegral_of_isOpenImmersion k
  let : Smooth (S g).hom := principalOpenSmooth g
  let : Smooth E.toOver.hom := E.presentation.smooth
  let : Smooth (M f g).hom := inferInstanceAs (Smooth ((f.left ⁻¹ᵁ U g).ι ≫ E.toOver.hom))
  let : Etale g₀.left := hEt
  let : IsFinite f.left := hFin
  let : IsFinite g₀.left := inferInstanceAs (IsFinite (f.left ∣_ U g))
  let : IsAffineHom g₀.left := inferInstance
  have hl : IsLocalHomeomorph (schemeComplexPoints.map g₀) :=
    (IntrinsicEtale.Construction.isLocalDiffeomorph_nativeScheme_affineEtale g₀).isLocalHomeomorph
  let u := gaussianPrincipalBasePointsHomeomorph g
  let v := coverOpenHomeomorph f g
  have hc (x : schemeComplexPoints (M f g)) : u (schemeComplexPoints.map g₀ x) =
      restrictedMap (q f) (V g) (v x) := by
    apply Subtype.ext
    change schemeComplexPoints.map (openSchemeInclusion B (U g)) (schemeComplexPoints.map g₀ x) =
      schemeComplexPoints.map f (schemeComplexPoints.map (openSchemeInclusion E.toOver (f.left ⁻¹ᵁ U g)) x)
    rw [← schemeComplexPoints.map_comp,← schemeComplexPoints.map_comp,restrictedSchemeMap_inclusion]
  have hMap : u ∘ schemeComplexPoints.map g₀ ∘ v.symm = restrictedMap (q f) (V g) := by
    funext x
    exact (hc (v.symm x)).trans (congrArg (fun t => restrictedMap (q f) (V g) t) (v.apply_symm_apply x))
  rw [← hMap]
  exact u.isLocalHomeomorph.comp (hl.comp v.symm.isLocalHomeomorph)

/-- The actual finite étale restricted parameter map supplies the
compact correction cover without an extra topological hypothesis. -/
def compactSurfaceCoverOfFiniteEtaleParameterMap (hDim : E.complexDimension = 1)
    (hFin : IsFinite f.left) (hg : g ≠ 0) (hEt : Etale (f.left ∣_ U g))
    (hN : Nonempty (f.left ⁻¹ᵁ U g)) : CompactSurfaceCover (V g) :=
  compactSurfaceCoverOfParameterMap f g hDim hFin hg (analyticRestriction_isLocalHomeomorph f g hEt hFin hN)

#print axioms compactSurfaceCoverOfFiniteEtaleParameterMap

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
