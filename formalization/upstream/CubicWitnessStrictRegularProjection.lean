import MumfordUpstream.CubicWitnessRegularManifold
import MumfordUpstream.CubicWitnessStrictOutside
import MumfordUpstream.CubicWitnessStrictSmoothStructure
import OAI.AlgebraicGeometry.Resolution.Blowups.SupportedBlowupSmoothGluing

/-! The strict transform projects to the original cubic and contains its algebraic regular open. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

namespace CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry Limits
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicProjectiveTopology
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev d := cubicDivisorToAmbient witnessCoefficients
private abbrev m := (witnessCompactModification h₀ h₁ hA hdet D hD).toBase
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev X := Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)

private theorem strictProjection_ker :
    d.ker ≤ (J h₀ h₁ hA hdet D hD ≫ m h₀ h₁ hA hdet D hD).ker := by
  let f := witnessGlobalStrictParameter h₀ h₁ hA hdet D hD
  let v := (witnessGlobalRegularPullback h₀ h₁ hA hdet D hD).ι
  let μ := m h₀ h₁ hA hdet D hD
  have hi : (J h₀ h₁ hA hdet D hD).ker = f.ker :=
    Scheme.IdealSheafData.ker_subschemeι _
  rw [Scheme.Hom.ker_comp, hi, ← Scheme.Hom.ker_comp]
  have h : f ≫ μ = (v ≫ pullback.snd μ d) ≫ d := by
    change (v ≫ pullback.fst μ d) ≫ μ = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
  rw [h]
  exact (v ≫ pullback.snd μ d).le_ker_comp d

/-- The actual strict transform projects into the original cubic. -/
def witnessStrictSchemeProjectionScheme :
    witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD ⟶ cubicDivisorScheme witnessCoefficients :=
  IsClosedImmersion.lift d (J h₀ h₁ hA hdet D hD ≫ m h₀ h₁ hA hdet D hD)
    (strictProjection_ker h₀ h₁ hA hdet D hD)

theorem witnessStrictSchemeProjectionScheme_toAmbient :
    witnessStrictSchemeProjectionScheme h₀ h₁ hA hdet D hD ≫ d =
      J h₀ h₁ hA hdet D hD ≫ m h₀ h₁ hA hdet D hD :=
  IsClosedImmersion.lift_fac d _ _

def witnessStrictSchemeProjection : X h₀ h₁ hA hdet D hD ⟶ compactWitnessSchemeOver := by
  let p := witnessStrictSchemeProjectionScheme h₀ h₁ hA hdet D hD
  refine Over.homMk p ?_
  change p ≫ d ≫ compactAmbientSchemeOver.hom =
    J h₀ h₁ hA hdet D hD ≫ m h₀ h₁ hA hdet D hD ≫ CubicAlgebraicFormsModel.cubicAmbientToComplex
  rw [cubicAmbient_structure_eq, ← Category.assoc p d, witnessStrictSchemeProjectionScheme_toAmbient,
    Category.assoc]
  rfl

private abbrev O := d ⁻¹ᵁ witnessModelOutside
private abbrev b := pullback.snd witnessModelOutside.ι d

private theorem originalRegularOpenOutside_range :
    Set.range O.ι = Set.range b := by
  rw [Scheme.Pullback.range_snd]
  have h : Set.range O.ι = (O : Set (cubicDivisorScheme witnessCoefficients)) := by
    rw [← Scheme.Hom.coe_opensRange, O.opensRange_ι]
  rw [h]
  change d ⁻¹' (witnessModelOutside : Set cubicAmbientScheme) = d ⁻¹' Set.range witnessModelOutside.ι
  rw [← Scheme.Hom.coe_opensRange, witnessModelOutside.opensRange_ι]

private def originalRegularOpenOutsideIso : O.toScheme ≅ pullback witnessModelOutside.ι d :=
  IsOpenImmersion.isoOfRangeEq O.ι b originalRegularOpenOutside_range

private theorem exists_strictOutsideMap :
    ∃ f : pullback witnessModelOutside.ι d ⟶ witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD,
      ∃ hF : IsOpenImmersion f,
      letI := hF
      f.opensRange = (J h₀ h₁ hA hdet D hD ≫ m h₀ h₁ hA hdet D hD) ⁻¹ᵁ witnessModelOutside ∧
      f ≫ J h₀ h₁ hA hdet D hD ≫ m h₀ h₁ hA hdet D hD = b ≫ d := by
  let M := witnessCompactModification h₀ h₁ hA hdet D hD
  obtain ⟨f,hf⟩ := witnessStrictOutside_isPullback h₀ h₁ hA hdet D hD
  let hF : IsOpenImmersion f := MorphismProperty.of_isPullback hf.flip inferInstance
  refine ⟨f,hF,?_,?_⟩
  · rw [OAI.AlgebraicGeometry.Resolution.Blowups.SupportedBlowupSmoothGluing.Construction.opensRange_of_open_pullback
      _ _ _ _ hf, ← M.outsideInclusion_preimage, ← Scheme.Hom.comp_preimage, M.outside.opensRange_ι]
    rfl
  · change f ≫ J h₀ h₁ hA hdet D hD ≫ M.toBase = pullback.snd M.outside.ι d ≫ d
    rw [← Category.assoc f, hf.w, Category.assoc, M.modelInclusion_toBase true]
    exact pullback.condition

private def strictOutsideMap : pullback witnessModelOutside.ι d ⟶ witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD :=
  Classical.choose (exists_strictOutsideMap h₀ h₁ hA hdet D hD)

private instance : IsOpenImmersion (strictOutsideMap h₀ h₁ hA hdet D hD) :=
  Classical.choose (Classical.choose_spec (exists_strictOutsideMap h₀ h₁ hA hdet D hD))

private theorem strictOutsideMap_toAmbient :
    strictOutsideMap h₀ h₁ hA hdet D hD ≫ J h₀ h₁ hA hdet D hD ≫ m h₀ h₁ hA hdet D hD = b ≫ d :=
  (Classical.choose_spec (Classical.choose_spec (exists_strictOutsideMap h₀ h₁ hA hdet D hD))).2

private def strictOriginalOpenMap :
    O.toScheme ⟶ witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD :=
  originalRegularOpenOutsideIso.hom ≫ strictOutsideMap h₀ h₁ hA hdet D hD

private theorem strictOriginalOpenMap_toOriginal :
    strictOriginalOpenMap h₀ h₁ hA hdet D hD ≫ witnessStrictSchemeProjectionScheme h₀ h₁ hA hdet D hD = O.ι := by
  let u := originalRegularOpenOutsideIso
  have hu : u.hom ≫ b = O.ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac O.ι b originalRegularOpenOutside_range
  apply (cancel_mono d).mp
  rw [Category.assoc, witnessStrictSchemeProjectionScheme_toAmbient]
  change (u.hom ≫ strictOutsideMap h₀ h₁ hA hdet D hD) ≫
    J h₀ h₁ hA hdet D hD ≫ m h₀ h₁ hA hdet D hD = O.ι ≫ d
  rw [Category.assoc, strictOutsideMap_toAmbient, ← Category.assoc, hu]

/-- The actual regular open included into the compact strict transform. -/
def witnessOriginalRegularInStrict :
    witnessOriginalRegularOver ⟶ X h₀ h₁ hA hdet D hD := by
  let p := witnessStrictSchemeProjection h₀ h₁ hA hdet D hD
  let q := strictOriginalOpenMap h₀ h₁ hA hdet D hD
  refine Over.homMk q ?_
  calc
    q ≫ (X h₀ h₁ hA hdet D hD).hom = q ≫ p.left ≫ compactWitnessSchemeOver.hom :=
      congrArg (fun i => q ≫ i) p.w.symm
    _ = O.ι ≫ compactWitnessSchemeOver.hom := by
      rw [← Category.assoc]
      exact congrArg (fun i => i ≫ compactWitnessSchemeOver.hom)
        (strictOriginalOpenMap_toOriginal h₀ h₁ hA hdet D hD)
    _ = witnessOriginalRegularOver.hom := witnessOriginalRegularInclusion.w

theorem witnessOriginalRegularInStrict_toOriginal :
    witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD ≫ witnessStrictSchemeProjection h₀ h₁ hA hdet D hD =
      witnessOriginalRegularInclusion :=
  Over.OverMorphism.ext (strictOriginalOpenMap_toOriginal h₀ h₁ hA hdet D hD)

/-- A genuine open immersion of the regular locus into the strict divisor. -/
instance witnessOriginalRegularInStrict_isOpenImmersion :
    IsOpenImmersion (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD).left := by
  let f := strictOutsideMap h₀ h₁ hA hdet D hD
  let : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (strictOutsideMap h₀ h₁ hA hdet D hD))
  change IsOpenImmersion (originalRegularOpenOutsideIso.hom ≫ f)
  infer_instance

/-- Its range is precisely the complement of the exceptional locus over
the two marked centres used by the algebraic filtered restriction. -/
theorem witnessOriginalRegularInStrict_opensRange :
    (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD).left.opensRange =
      (J h₀ h₁ hA hdet D hD ≫ m h₀ h₁ hA hdet D hD) ⁻¹ᵁ witnessModelOutside := by
  let f := strictOutsideMap h₀ h₁ hA hdet D hD
  let : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (strictOutsideMap h₀ h₁ hA hdet D hD))
  change (originalRegularOpenOutsideIso.hom ≫ f).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact (Classical.choose_spec (Classical.choose_spec (exists_strictOutsideMap h₀ h₁ hA hdet D hD))).1

#print axioms witnessOriginalRegularInStrict_opensRange

end CubicWitnessFiniteAffineAmbient
end
end MumfordUpstream
