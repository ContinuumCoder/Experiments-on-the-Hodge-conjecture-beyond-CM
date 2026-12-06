import MumfordUpstream.CubicWitnessOutsideIdealMap
import MumfordUpstream.CubicWitnessModificationComplementScheme
import MumfordUpstream.CubicWitnessCrossingLogForms
import OAI.AlgebraicGeometry.Resolution.Blowups.ControlledIdealKernel

/-! Over the original regular ambient, the compact logarithmic boundary is
the original regular cubic as a closed subscheme. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3700000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev j := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev k := (M h₀ h₁ hA hdet D hD).outsideInclusion
private abbrev X : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)

def witnessRegularAmbientToModification : witnessRegularAmbientOver ⟶ X h₀ h₁ hA hdet D hD :=
  Over.homMk (k h₀ h₁ hA hdet D hD) (by
    let m := M h₀ h₁ hA hdet D hD
    change m.outsideInclusion ≫ m.toBase ≫ cubicAmbientToComplex =
      m.outside.ι ≫ compactAmbientSchemeOver.hom
    rw [← Category.assoc, m.modelInclusion_toBase true, cubicAmbient_structure_eq]
    rfl)

instance witnessRegularAmbientToModification_open :
    IsOpenImmersion (witnessRegularAmbientToModification h₀ h₁ hA hdet D hD).left :=
  inferInstanceAs (IsOpenImmersion (k h₀ h₁ hA hdet D hD))

theorem witnessCommonOpen_through_regularAmbient :
    ((witnessModificationComplementProjection h₀ h₁ hA hdet D hD) ≫
      witnessOriginalComplementInRegular).left ≫
        (witnessRegularAmbientToModification h₀ h₁ hA hdet D hD).left =
        (witnessModificationComplementInclusion h₀ h₁ hA hdet D hD).left := by
  let m := M h₀ h₁ hA hdet D hD
  let i := (witnessModificationComplementInclusion h₀ h₁ hA hdet D hD).left
  let p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
  let q := (p ≫ witnessOriginalComplementInRegular).left
  have h : i ≫ m.toBase = q ≫ m.outside.ι := by
    have h₁ := congrArg (Over.forget _).map
      (witnessModificationComplementProjection_comm h₀ h₁ hA hdet D hD)
    have h₂ := congrArg (Over.forget _).map witnessOriginalComplementInRegular_comp
    change p.left ≫ witnessOriginalComplementInclusion.left = i ≫ m.toBase at h₁
    change witnessOriginalComplementInRegular.left ≫ m.outside.ι = witnessOriginalComplementInclusion.left at h₂
    change i ≫ m.toBase = (p.left ≫ witnessOriginalComplementInRegular.left) ≫ m.outside.ι
    rw [Category.assoc,h₂,h₁]
  let H := m.outside_isPullback
  let l := H.lift i q h
  have h₁ : l ≫ m.outsideInclusion = i := H.lift_fst _ _ _
  have h₂ : l ≫ 𝟙 _ = q := H.lift_snd _ _ _
  rw [Category.comp_id] at h₂
  change q ≫ m.outsideInclusion = i
  rwa [← h₂]

theorem witnessExceptional_comap_regularAmbient :
    (E h₀ h₁ hA hdet D hD).comap (k h₀ h₁ hA hdet D hD) = ⊤ := by
  let m := M h₀ h₁ hA hdet D hD
  let e := E h₀ h₁ hA hdet D hD
  change e.comap m.outsideInclusion = ⊤
  apply ControlledIdealKernel.Construction.idealSheaf_comap_eq_top_of_avoids_support
  intro x
  change m.outsideInclusion x ∉ ((compactCubicCenterIdeal h₀ h₁ hA hdet D).comap m.toBase).radical.support
  rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap]
  change m.toBase (m.outsideInclusion x) ∉
    ((compactCubicCenterIdeal h₀ h₁ hA hdet D).support : Set cubicAmbientScheme)
  rw [compactCubicCenterIdeal_support h₀ h₁ hA hdet D hD, ← Scheme.Hom.comp_apply,
    m.modelInclusion_toBase true]
  exact x.property

theorem witnessStrict_comap_regularAmbient :
    (j h₀ h₁ hA hdet D hD).ker.comap (k h₀ h₁ hA hdet D hD) =
      witnessRegularDivisorInclusion.left.ker := by
  let m := M h₀ h₁ hA hdet D hD
  let d := cubicDivisorToAmbient witnessCoefficients
  let i := j h₀ h₁ hA hdet D hD
  let : IsClosedImmersion i := inferInstanceAs
    (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
  obtain ⟨_,H⟩ := witnessStrictOutside_isPullback h₀ h₁ hA hdet D hD
  let a := pullback.fst m.outside.ι d
  have h : i.ker.comap m.outsideInclusion = a.ker := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i m.outsideInclusion,
      ← H.flip.isoPullback_inv_fst, Scheme.Hom.ker_comp_of_isIso]
  change i.ker.comap m.outsideInclusion = (d ∣_ m.outside).ker
  rw [h]
  let H₀ := isPullback_morphismRestrict d m.outside
  have h₀' : H₀.isoPullback.inv ≫ (d ∣_ m.outside) = a := H₀.isoPullback_inv_fst
  rw [← h₀', Scheme.Hom.ker_comp_of_isIso]

theorem witnessCrossing_comap_regularAmbient :
    (witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD).comap
      (witnessRegularAmbientToModification h₀ h₁ hA hdet D hD).left =
        witnessRegularDivisorInclusion.left.ker := by
  let m := M h₀ h₁ hA hdet D hD
  let i := j h₀ h₁ hA hdet D hD
  let e := E h₀ h₁ hA hdet D hD
  change (i.ker * e).comap m.outsideInclusion = _
  rw [pullbackIdeal_mul,
    witnessExceptional_comap_regularAmbient h₀ h₁ hA hdet D hD]
  change i.ker.comap m.outsideInclusion * 1 = _
  rw [mul_one]
  exact witnessStrict_comap_regularAmbient h₀ h₁ hA hdet D hD

#print axioms witnessExceptional_comap_regularAmbient
#print axioms witnessStrict_comap_regularAmbient
#print axioms witnessCrossing_comap_regularAmbient
#print axioms witnessCommonOpen_through_regularAmbient

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
