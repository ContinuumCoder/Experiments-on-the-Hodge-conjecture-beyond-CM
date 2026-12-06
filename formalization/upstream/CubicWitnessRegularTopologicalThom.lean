import MumfordUpstream.CubicWitnessRegularThom
import MumfordUpstream.CubicRegularAmbientBetti
import MumfordUpstream.CubicRelativeCompactSupportGerms
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportHomeomorph

/-! The scheme-theoretic Thom isomorphism on the regular cubic concerns
the actual topological divisor and the original ambient relative
cohomology group. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAmbientTopology CubicProjectiveTopology CubicRegularAmbient
open CubicRelativePointSigns CubicRelativeGermVanishing RelativeSupportPullback
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Basic
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportColimit
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportHomeomorph

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev i := witnessRegularDivisorInclusion
private abbrev j := ambientRegularOpen.inclusion'
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev X := witnessOriginalRegularOver
private abbrev Y := witnessRegularAmbientOver
private abbrev E := witnessRegularAmbientPointHomeomorph
private abbrev D := witnessOriginalRegularPointHomeomorph
private abbrev V := j ⁻¹' (ambientComplement : Set ambientTop)
private abbrev B := (Set.range (schemeComplexPoints.map i))ᶜ

/-- The punctured ambient scheme-point homeomorphism identifies the
actual algebraic and topological complements of the regular divisor. -/
theorem witnessRegularAmbientPointHomeomorph_complement : E ⁻¹' B = V := by
  ext y
  change E y ∉ Set.range (schemeComplexPoints.map i) ↔
    j y ∉ Set.range witnessInclusion
  apply not_congr
  change E y ∈ Set.range (schemeComplexPoints.map i) ↔
    y ∈ Subtype.val ⁻¹' Set.range witnessInclusion
  rw [← regularCubicInclusion_range]
  constructor
  · rintro ⟨u,hu⟩
    let x := D.symm u
    have h := witnessRegularDivisorInclusion_points x
    rw [show D x = u from D.apply_symm_apply u, hu] at h
    exact ⟨x,E.injective h.symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨D x,witnessRegularDivisorInclusion_points x⟩

/-- The topological normal pair and the normal pair of scheme points
compute the same relative singular cohomology. -/
def witnessRegularAmbientSchemeRelativeIso (K : Type) [Field K] (n : ℕ) :
    relativeSingularCohomology (ModuleCat.of K K) ambientRegularTop V n ≅
      relativeSingularCohomology (ModuleCat.of K K) (TopCat.of (schemeComplexPoints Y)) B n := by
  let C := ModuleCat.of K K
  let e : ambientRegularTop ≅ TopCat.of (schemeComplexPoints Y) := TopCat.isoOfHomeo E
  let h := witnessRegularAmbientPointHomeomorph_complement
  let h₁ : Set.MapsTo e.hom V B := fun x hx => by
    have hp : x ∈ E ⁻¹' B := h.symm ▸ hx
    exact hp
  let h₂ : Set.MapsTo e.inv B V := fun x hx => by
    have hp : E (E.symm x) ∈ B := by simpa only [E.apply_symm_apply] using hx
    exact h ▸ (show E.symm x ∈ E ⁻¹' B from hp)
  refine ⟨relativeSingularCohomologyMap C e.inv h₂ n,
    relativeSingularCohomologyMap C e.hom h₁ n, ?_, ?_⟩
  · change HomologicalComplex.homologyMap (relativeSingularCochainsMap C e.inv h₂) n ≫
      HomologicalComplex.homologyMap (relativeSingularCochainsMap C e.hom h₁) n = _
    rw [← HomologicalComplex.homologyMap_comp,
      relativeSingularCochainsMap_comp_eq_id C e.hom e.inv h₁ h₂ e.hom_inv_id,
      HomologicalComplex.homologyMap_id]
  · change HomologicalComplex.homologyMap (relativeSingularCochainsMap C e.hom h₁) n ≫
      HomologicalComplex.homologyMap (relativeSingularCochainsMap C e.inv h₂) n = _
    rw [← HomologicalComplex.homologyMap_comp,
      relativeSingularCochainsMap_comp_eq_id C e.inv e.hom h₂ h₁ e.inv_hom_id,
      HomologicalComplex.homologyMap_id]

private abbrev regularAmbientSchemeRelativeIso := witnessRegularAmbientSchemeRelativeIso ℚ

/-- The original regular cubic's degree-four cohomology maps
isomorphically to the actual compact ambient relative group by the
complex Thom isomorphism and excision of the two marked points. -/
def witnessRegularCubicCompactRelativeThomIso :
    singularCohomology Q cubicRegularTop 4 ≅
      relativeSingularCohomology Q ambientTop (ambientComplement : Set ambientTop) 6 := by
  let eD : cubicRegularTop ≅ TopCat.of (schemeComplexPoints X) := TopCat.isoOfHomeo D
  let e := (Functor.singularCohomologyFunctor Q 4).mapIso eD.op.symm
  let r := relativeSingularCohomologyMap Q j (A := V) (B := (ambientComplement : Set ambientTop))
    (fun _ hx => hx) 6
  let : IsIso r := ambientCubicRelativeRestriction_isIso ℚ 6 (by decide)
  exact e ≪≫ witnessRegularDivisorThomIso ≪≫ (regularAmbientSchemeRelativeIso 6).symm ≪≫ (asIso r).symm

/-- The same regular Thom isomorphism sends every class obtained from
compact support into the kernel of both actual singular point germs. -/
theorem witnessRegularCubicCompactRelativeThomIso_zero_germs
    (x : compactSupportedCohomology Q cubicRegularTop 4) :
    globalRelativeClass 6 (witnessRegularCubicCompactRelativeThomIso.hom
      (compactSupportedCohomologyForget Q cubicRegularTop 4 x)) = 0 := by
  let eD : cubicRegularTop ≅ TopCat.of (schemeComplexPoints X) := TopCat.isoOfHomeo D
  let e : singularCohomology Q cubicRegularTop 4 ≅
      singularCohomology Q (TopCat.of (schemeComplexPoints X)) 4 :=
    (Functor.singularCohomologyFunctor Q 4).mapIso eD.op.symm
  let f := compactSupportedCohomologyHomeomorphIso Q
    (X := TopCat.of (schemeComplexPoints X)) (Y := cubicRegularTop) D.symm 4
  have hf : f.hom ≫ compactSupportedCohomologyForget Q (TopCat.of (schemeComplexPoints X)) 4 =
      compactSupportedCohomologyForget Q cubicRegularTop 4 ≫ e.hom :=
    compactSupportedCohomologyHomeomorphIso_forget Q
      (X := TopCat.of (schemeComplexPoints X)) (Y := cubicRegularTop) D.symm 4
  obtain ⟨L,b,hb⟩ := compactSupportedCohomology_exists_stage Q
    (TopCat.of (schemeComplexPoints X)) 4 (f.hom x)
  have hL : relativeCohomologyInclusion Q (TopCat.of (schemeComplexPoints X))
      (L : Set (schemeComplexPoints X))ᶜ 4 b =
        e.hom (compactSupportedCohomologyForget Q cubicRegularTop 4 x) := by
    have h := ConcreteCategory.congr_hom
      (compactSupportCohomologyι_forget Q (TopCat.of (schemeComplexPoints X)) L 4) b
    change compactSupportedCohomologyForget Q (TopCat.of (schemeComplexPoints X)) 4
      (compactSupportCohomologyι Q (TopCat.of (schemeComplexPoints X)) L 4 b) = _ at h
    rw [hb] at h
    exact h.symm.trans (ConcreteCategory.congr_hom hf x)
  let S := (schemeComplexPoints.map i) '' (L : Set (schemeComplexPoints X))
  obtain ⟨y,hy⟩ := witnessRegularDivisorThomIso_stage L b
  let K : Set ambientTop := (fun u => j (E.symm u)) '' S
  have hK : IsCompact K :=
    (L.isCompact.image (schemeComplexPoints.continuous_map i)).image
      (j.hom.continuous.comp E.symm.continuous)
  have hKU : K ⊆ (ambientRegularOpen : Set ambientTop) := by
    rintro _ ⟨u,_,rfl⟩
    exact (E.symm u).property
  have hKO : K ⊆ (ambientComplement : Set ambientTop)ᶜ := by
    rintro _ ⟨_,⟨v,_,rfl⟩,rfl⟩ h
    let w := D.symm v
    have hw := witnessRegularDivisorInclusion_points w
    rw [show D w = v from D.apply_symm_apply v] at hw
    exact h ⟨w.val,congrArg j (((E.symm_apply_eq).2 hw).symm)⟩
  let F : ambientRegularTop ⟶ TopCat.of (schemeComplexPoints Y) := TopCat.ofHom ⟨E,E.continuous⟩
  let hF : Set.MapsTo F (j ⁻¹' Kᶜ) Sᶜ := by
    intro u hu hu'
    exact hu ⟨E u,hu',congrArg j (E.symm_apply_apply u)⟩
  let hB : Set.MapsTo F V B := fun u hu =>
    show u ∈ E ⁻¹' B from witnessRegularAmbientPointHomeomorph_complement.symm ▸ hu
  let r := relativeSingularCohomologyMap Q j (A := V) (B := (ambientComplement : Set ambientTop))
    (fun _ hx => hx) 6
  let : IsIso r := ambientCubicRelativeRestriction_isIso ℚ 6 (by decide)
  let z := compactSupportedCohomologyForget Q cubicRegularTop 4 x
  have hr : r (witnessRegularCubicCompactRelativeThomIso.hom z) =
      relativeSingularCohomologyMap Q F hB 6 (witnessRegularDivisorThomIso.hom (e.hom z)) := by
    change r ((asIso r).inv ((regularAmbientSchemeRelativeIso 6).inv
      (witnessRegularDivisorThomIso.hom (e.hom z)))) = _
    exact Iso.inv_hom_id_apply (asIso r) _
  apply compactRelativeSixClass_zero_of_regular_compact_support K hK hKU hKO _
    (relativeSingularCohomologyMap Q F hF 6 y)
  rw [hr, ← hL, ← hy]
  change (relativeSingularCohomologyMap Q F hF 6 ≫
      relativeSingularCohomologyMap Q (𝟙 ambientRegularTop) (A := V) (B := j ⁻¹' Kᶜ)
        (fun _ hx hu => hKO hu hx) 6) y =
    (relativeSingularCohomologyMap Q (𝟙 (TopCat.of (schemeComplexPoints Y)))
      (A := B) (B := Sᶜ) (fun _ hx ⟨w,_,hw⟩ => hx ⟨w,hw⟩) 6 ≫
      relativeSingularCohomologyMap Q F hB 6) y
  rw [relativeSingularCohomologyMap_comp, relativeSingularCohomologyMap_comp]
  exact ConcreteCategory.congr_hom (relativeMap_congr
    (show 𝟙 ambientRegularTop ≫ F = F ≫ 𝟙 _ by simp) _ _ 6) y

#print axioms witnessRegularAmbientPointHomeomorph_complement
#print axioms witnessRegularCubicCompactRelativeThomIso
#print axioms witnessRegularCubicCompactRelativeThomIso_zero_germs

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
