import MumfordUpstream.CubicWitnessRegularLogBoundary
import MumfordUpstream.CubicWitnessRelaxedDerivedOpen
import MumfordUpstream.NativeHolomorphicSheafPullback

/-! The analytic complement projection and the regular ambient inclusion
give the actual map of the common complement to the compact Zariski site. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev V := witnessOriginalComplementOver
private abbrev P := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
private abbrev Y := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev W (Z : Over complexBase) := Open.AffineIsoEvaluation.analyticOpen Z ⊤
private abbrev T (Z : Over complexBase) := TopCat.of (↥(W Z))
private abbrev k := witnessRegularAmbientToModification h₀ h₁ hA hdet D hD
private abbrev j := witnessOriginalComplementInRegular

private def topInclusion (Z : Over complexBase) : T Z ⟶ TopCat.of (schemeComplexPoints Z) :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def witnessCommonOpenToOriginalTop : T (U h₀ h₁ hA hdet D hD) ⟶ T V :=
  TopCat.ofHom ⟨analyticOpenRestriction (P h₀ h₁ hA hdet D hD) (W V),
    (analyticOpenRestriction_contMDiff (P h₀ h₁ hA hdet D hD) (W V)).continuous⟩

def witnessOriginalTopToCommonOpen : T V ⟶ T (U h₀ h₁ hA hdet D hD) :=
  TopCat.ofHom ⟨analyticOpenRestriction (inv (P h₀ h₁ hA hdet D hD)) (W (U h₀ h₁ hA hdet D hD)),
    (analyticOpenRestriction_contMDiff (inv (P h₀ h₁ hA hdet D hD)) (W (U h₀ h₁ hA hdet D hD))).continuous⟩

theorem witnessOriginalTopToCommonOpen_comp :
    witnessOriginalTopToCommonOpen h₀ h₁ hA hdet D hD ≫ witnessCommonOpenToOriginalTop h₀ h₁ hA hdet D hD =
      𝟙 (T V) := by
  let p := P h₀ h₁ hA hdet D hD
  apply TopCat.ext
  intro x
  apply Subtype.ext
  change schemeComplexPoints.map p (schemeComplexPoints.map (inv p) x.val) = x.val
  rw [← schemeComplexPoints.map_comp,IsIso.inv_hom_id]
  rfl

theorem witnessCommonOpenToOriginalTop_comp :
    witnessCommonOpenToOriginalTop h₀ h₁ hA hdet D hD ≫ witnessOriginalTopToCommonOpen h₀ h₁ hA hdet D hD =
      𝟙 (T (U h₀ h₁ hA hdet D hD)) := by
  let p := P h₀ h₁ hA hdet D hD
  apply TopCat.ext
  intro x
  apply Subtype.ext
  change schemeComplexPoints.map (inv p) (schemeComplexPoints.map p x.val) = x.val
  rw [← schemeComplexPoints.map_comp,IsIso.hom_inv_id]
  rfl

def witnessOriginalTopToRegularAnalytic :
    T V ⟶ TopCat.of (schemeComplexPoints witnessRegularAmbientOver) :=
  topInclusion V ≫ schemeComplexPointsFunctor.map j

def witnessOriginalTopToCompactZariski : T V ⟶ Y h₀ h₁ hA hdet D hD :=
  witnessOriginalTopToRegularAnalytic ≫ Analytification.Base.analytificationMap witnessRegularAmbientOver ≫
    (k h₀ h₁ hA hdet D hD).left.base

theorem witnessCommonComplementToZariski_factors_regular :
    witnessCommonOpenToOriginalTop h₀ h₁ hA hdet D hD ≫
      witnessOriginalTopToCompactZariski h₀ h₁ hA hdet D hD =
        witnessCommonComplementToZariski h₀ h₁ hA hdet D hD := by
  let p := P h₀ h₁ hA hdet D hD
  let m := witnessCommonOpenToOriginalTop h₀ h₁ hA hdet D hD
  let Z := U h₀ h₁ hA hdet D hD
  let a := Analytification.Base.analytificationMap
  let F := schemeComplexPointsFunctor
  let b := (k h₀ h₁ hA hdet D hD).left.base
  have hTop : m ≫ topInclusion V = topInclusion Z ≫ F.map p := rfl
  let X₀ := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel
  have h := congrArg (fun u : Z.left ⟶ X₀ => u.base)
    (witnessCommonOpen_through_regularAmbient h₀ h₁ hA hdet D hD)
  change (p.left.base ≫ j.left.base) ≫ b =
    (witnessModificationComplementInclusion h₀ h₁ hA hdet D hD).left.base at h
  have hp := Analytification.Base.analytificationMap_naturality p
  have hj := Analytification.Base.analytificationMap_naturality j
  change F.map p ≫ a V = a Z ≫ p.left.base at hp
  change F.map j ≫ a witnessRegularAmbientOver = a V ≫ j.left.base at hj
  change m ≫ (topInclusion V ≫ F.map j) ≫ a witnessRegularAmbientOver ≫ b =
    topInclusion Z ≫ a Z ≫ (witnessModificationComplementInclusion h₀ h₁ hA hdet D hD).left.base
  calc
    _ = (m ≫ topInclusion V) ≫ (F.map j ≫ a witnessRegularAmbientOver) ≫ b := by
      simp only [Category.assoc]
    _ = (topInclusion Z ≫ F.map p) ≫ (a V ≫ j.left.base) ≫ b := by rw [hTop,hj]
    _ = topInclusion Z ≫ (F.map p ≫ a V) ≫ j.left.base ≫ b := by simp only [Category.assoc]
    _ = topInclusion Z ≫ a Z ≫ ((p.left.base ≫ j.left.base) ≫ b) := by
      rw [hp]
      simp only [Category.assoc]
    _ = _ := by rw [h]

theorem witnessOriginalTopToCompactZariski_factors_common :
    witnessOriginalTopToCommonOpen h₀ h₁ hA hdet D hD ≫ witnessCommonComplementToZariski h₀ h₁ hA hdet D hD =
      witnessOriginalTopToCompactZariski h₀ h₁ hA hdet D hD := by
  rw [← witnessCommonComplementToZariski_factors_regular h₀ h₁ hA hdet D hD, ← Category.assoc,
    witnessOriginalTopToCommonOpen_comp, Category.id_comp]

def witnessOriginalFullToCommonTop (x : schemeComplexPoints V) : W (U h₀ h₁ hA hdet D hD) :=
  ⟨schemeComplexPoints.map (inv (P h₀ h₁ hA hdet D hD)) x,trivial⟩

theorem witnessOriginalFullToCommonTop_holomorphic :
    ContMDiff 𝓘(ℂ,RegularSmoothness.NativeModel V)
      𝓘(ℂ,RegularSmoothness.NativeModel (U h₀ h₁ hA hdet D hD)) ∞
      (witnessOriginalFullToCommonTop h₀ h₁ hA hdet D hD) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps.contMDiff_nativeScheme_map
    (inv (P h₀ h₁ hA hdet D hD)) ∞

def witnessOriginalFullToCommonTopHom :
    TopCat.of (schemeComplexPoints V) ⟶ T (U h₀ h₁ hA hdet D hD) :=
  TopCat.ofHom ⟨witnessOriginalFullToCommonTop h₀ h₁ hA hdet D hD,
    (witnessOriginalFullToCommonTop_holomorphic h₀ h₁ hA hdet D hD).continuous⟩

def witnessOriginalFullToCompactZariski : TopCat.of (schemeComplexPoints V) ⟶ Y h₀ h₁ hA hdet D hD :=
  schemeComplexPointsFunctor.map j ≫ Analytification.Base.analytificationMap witnessRegularAmbientOver ≫
    (k h₀ h₁ hA hdet D hD).left.base

theorem witnessOriginalFullToCompactZariski_factors_common :
    witnessOriginalFullToCommonTopHom h₀ h₁ hA hdet D hD ≫ witnessCommonComplementToZariski h₀ h₁ hA hdet D hD =
      witnessOriginalFullToCompactZariski h₀ h₁ hA hdet D hD := by
  let g : TopCat.of (schemeComplexPoints V) ⟶ T V :=
    TopCat.ofHom ⟨fun x => ⟨x,trivial⟩,continuous_id.subtype_mk _⟩
  change (g ≫ witnessOriginalTopToCommonOpen h₀ h₁ hA hdet D hD) ≫
    witnessCommonComplementToZariski h₀ h₁ hA hdet D hD = _
  rw [Category.assoc,witnessOriginalTopToCompactZariski_factors_common]
  unfold witnessOriginalTopToCompactZariski witnessOriginalTopToRegularAnalytic witnessOriginalFullToCompactZariski
  have h : g ≫ topInclusion V = 𝟙 _ := rfl
  simp only [Category.assoc]
  rw [← Category.assoc g (topInclusion V),h,Category.id_comp]

#print axioms witnessCommonComplementToZariski_factors_regular
#print axioms witnessOriginalTopToCommonOpen_comp
#print axioms witnessCommonOpenToOriginalTop_comp
#print axioms witnessOriginalTopToCompactZariski_factors_common
#print axioms witnessOriginalFullToCompactZariski_factors_common

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
