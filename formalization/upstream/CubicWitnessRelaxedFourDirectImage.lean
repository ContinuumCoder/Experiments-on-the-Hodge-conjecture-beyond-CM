import MumfordUpstream.AffineSpecModuleSections
import MumfordUpstream.PushforwardAffineOpenSections
import MumfordUpstream.CubicWitnessProjectiveHartogs
import MumfordUpstream.CubicWitnessBaseFunctionHartogs
import MumfordUpstream.CubicNewtonRelaxedFlatSections
import MumfordUpstream.CubicWitnessRelaxedFourToOriginal
import MumfordUpstream.CubicWitnessPoleMapOutsideIso
import MumfordUpstream.CartierLogDenseRestriction
import MumfordUpstream.CubicAmbientIntegral
import MumfordUpstream.CubicWitnessLogDenseRestriction
import MumfordUpstream.CubicWitnessResidueSheafSequence
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Image
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-! The relaxed four-form direct image is the original simple-pole
sheaf. Flat descent yields finite projective sections locally on the
base; Hartogs extends their identification across the two centers. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open AlgebraicExteriorModuleSheaf CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Image
open MumfordUpstream.AffineCoverDirectImageComparison
open MumfordUpstream.HigherDirectImageFaithfullyFlatLocal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev modif := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev X := (modif h₀ h₁ hA hdet D hD).globalModel
private abbrev π := (modif h₀ h₁ hA hdet D hD).toBase
private abbrev L := witnessRelaxedSimpleFour h₀ h₁ hA hdet D hD
private abbrev M := (Scheme.Modules.pushforward (π h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD)
private abbrev N := witnessOriginalSimplePoleModule
private abbrev U := witnessModelOutside

variable (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev cmp :=
  witnessRelaxedFourPushforwardToOriginal h₀ h₁ hA hdet D hD
    (witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm)

include h₀ h₁ hA hdet D hD in
private theorem outside_dense : Dense (U : Set cubicAmbientScheme) := by
  let : IsIntegral cubicAmbientScheme := cubicAmbientScheme_isIntegral
  let : IsIntegral (X h₀ h₁ hA hdet D hD) := witnessModification_isIntegral h₀ h₁ hA hdet D hD
  obtain ⟨x,hx⟩ := (witnessCompactModification_outside_dense h₀ h₁ hA hdet D hD).nonempty
  exact U.isOpen.dense ⟨(π h₀ h₁ hA hdet D hD) x,hx⟩

include h₀ h₁ hA hdet D hD in
private theorem originalSimplePole_restrict_injective (V : cubicAmbientScheme.Opens) :
    Function.Injective (N.val.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) := by
  let A := cubicAmbientOverComplex
  let : Smooth A.hom := cubicAmbientToComplex_smooth
  let : IsIntegral A.left := cubicAmbientScheme_isIntegral
  let : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  let j := cubicDivisorToAmbient witnessCoefficients
  let hj := cartierIdealModule_isInvertible j (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
  exact cartierSimplePole_restrict_injective A j 4 hj U
    (outside_dense h₀ h₁ hA hdet D hD) V

include hForm in
private theorem relaxedSimplePole_restrict_bijective
    (j : Fin 2)
    (c : ComparisonChart (π := π h₀ h₁ hA hdet D hD) (π' := witnessNewtonToAmbient)
      (L h₀ h₁ hA hdet D hD) (newtonRelaxedSimpleFour (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j)))
    (V : cubicAmbientScheme.Opens) (hV : IsAffineOpen V)
    (hf : V ≤ witnessFiniteAffineEmbedding.opensRange) (hc : V ≤ c.imageOpen) :
    Function.Bijective ((M h₀ h₁ hA hdet D hD).val.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) := by
  let f := π h₀ h₁ hA hdet D hD
  let L₀ := L h₀ h₁ hA hdet D hD
  let M₀ := M h₀ h₁ hA hdet D hD
  let : IsProper f := witnessCompactModification_proper h₀ h₁ hA hdet D hD
  let : cubicAmbientScheme.IsSeparated := ⟨by
    let : IsProper cubicAmbientToComplex :=
      (Classical.choice CubicAmbientScroll.cubicAmbient_projectivePresentation).isProper
    rw [← terminal.comp_from cubicAmbientToComplex]
    infer_instance⟩
  let : (X h₀ h₁ hA hdet D hD).IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  let : L₀.IsQuasicoherent := witnessRelaxedSimpleFour_isQuasicoherent h₀ h₁ hA hdet D hD hForm
  let : M₀.IsQuasicoherent := quasiCompact_separated_directImage_quasicoherent f L₀
  have hComparison := flat_finiteSections_of_comparisonChart L₀
    (newtonRelaxedSimpleFour (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j)) c V hV hc (by
      intro T Y hT g hg b ρ H
      obtain ⟨κ,δ,p,G,hκ,ht,hG,hEq⟩ := hForm j
      rw [hEq]
      exact newtonRelaxedFour_flat_sections κ δ p hκ ht G hG H)
  obtain ⟨hFlat,hFinite⟩ := pushforwardAffineOpenSections_flat_finite f V L₀ hComparison.1 hComparison.2
  let A := cubicAmbientOverComplex
  let : Smooth A.hom := cubicAmbientToComplex_smooth
  let : IsLocallyNoetherian cubicAmbientScheme := LocallyOfFiniteType.isLocallyNoetherian A.hom
  let : IsNoetherianRing Γ(cubicAmbientScheme,V) := IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
  let : Module.Flat Γ(cubicAmbientScheme,V) Γ(M₀,V) := hFlat
  let : Module.Finite Γ(cubicAmbientScheme,V) Γ(M₀,V) := hFinite
  let e := fromSpecModuleSectionsEquiv hV M₀
  let P := M₀.restrict hV.fromSpec
  let C := (moduleSpecΓFunctor (R := Γ(cubicAmbientScheme,V))).obj P
  let : P.IsQuasicoherent := inferInstance
  let : Module.Flat Γ(cubicAmbientScheme,V) C := Module.Flat.of_linearEquiv e
  let : Module.Finite Γ(cubicAmbientScheme,V) C := Module.Finite.equiv e.symm
  let : Module.FinitePresentation Γ(cubicAmbientScheme,V) C := Module.finitePresentation_of_finite _ _
  let : Module.Projective Γ(cubicAmbientScheme,V) C := Module.Flat.projective_of_finitePresentation
  have hRing := fromSpec_hartogs_of_open hV U (witnessCompactFunctions_hartogs_on_finite V hf)
  exact fromSpec_moduleRestriction_bijective_of_hartogs hV U M₀
    (affineProjective_hartogs_of_functions P _ hRing)

private theorem restrictMap_bijective_on_open
    (hOff : IsIso ((Scheme.Modules.restrictFunctor U.ι).map (cmp h₀ h₁ hA hdet D hD hForm)))
    (V : cubicAmbientScheme.Opens)
    (hM : Function.Bijective ((M h₀ h₁ hA hdet D hD).val.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)) :
    Function.Bijective ((cmp h₀ h₁ hA hdet D hD hForm).val.app (op V)) := by
  let t := cmp h₀ h₁ hA hdet D hD hForm
  let : IsIso ((Scheme.Modules.restrictFunctor U.ι).map t) := hOff
  let W := U ⊓ V
  let i : W ⟶ V := homOfLE inf_le_right
  let M₀ := (Scheme.Modules.pushforward (π h₀ h₁ hA hdet D hD)).obj
    (witnessRelaxedSimplePoleModule h₀ h₁ hA hdet D hD)
  change Function.Bijective (M₀.val.map i.op) at hM
  have ht := moduleMap_app_bijective_of_restrict_isIso U t W (inf_le_left : W ≤ U)
  have hN : Function.Injective (N.val.map i.op) :=
    originalSimplePole_restrict_injective h₀ h₁ hA hdet D hD V
  constructor
  · intro a b h
    apply hM.injective
    apply ht.injective
    have hh := congrArg (N.val.map i.op ·) h
    exact (PresheafOfModules.naturality_apply t.val i.op a).trans
      (hh.trans (PresheafOfModules.naturality_apply t.val i.op b).symm)
  · intro b
    obtain ⟨s,hs⟩ := ht.surjective (N.val.map i.op b)
    obtain ⟨a,ha⟩ := hM.surjective s
    exact ⟨a,hN ((PresheafOfModules.naturality_apply t.val i.op a).symm.trans
      ((congrArg (t.val.app (op W) ·) ha).trans hs))⟩

theorem witnessRelaxedFourPushforwardToOriginal_isIso_of_outside
    (hOff : IsIso ((Scheme.Modules.restrictFunctor U.ι).map (cmp h₀ h₁ hA hdet D hD hForm))) :
    IsIso (cmp h₀ h₁ hA hdet D hD hForm) := by
  let t := cmp h₀ h₁ hA hdet D hD hForm
  let : IsIso ((Scheme.Modules.restrictFunctor U.ι).map t) := hOff
  let F := SheafOfModules.toSheaf cubicAmbientScheme.ringCatSheaf
  choose c hc using witnessRelaxedSimpleFour_comparisonCharts h₀ h₁ hA hdet D hD hForm
  let W : Option (Fin 2) → cubicAmbientScheme.Opens :=
    fun i => i.elim U (fun j => (c j).imageOpen ⊓ witnessFiniteAffineEmbedding.opensRange)
  have hW (x : cubicAmbientScheme) : ∃ j, x ∈ W j := by
    by_cases hx : x ∈ witnessCompactPoints
    · obtain ⟨j,rfl⟩ := hx
      exact ⟨some j,hc j,⟨witnessFinitePoint j,rfl⟩⟩
    · exact ⟨none,hx⟩
  let I := {V : cubicAmbientScheme.Opens // IsAffineOpen V ∧ ∃ j, V ≤ W j}
  have hB : Opens.IsBasis (Set.range (Subtype.val : I → cubicAmbientScheme.Opens)) := by
    rw [Subtype.range_coe_subtype]
    exact affineBasis_subordinate W hW
  let : IsIso (F.map t) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hB
    rintro ⟨V,hV,⟨j,hVj⟩⟩
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (t.val.app (op V))
    cases j with
    | none => exact moduleMap_app_bijective_of_restrict_isIso U t V hVj
    | some j =>
      exact restrictMap_bijective_on_open h₀ h₁ hA hdet D hD hForm hOff V
        (relaxedSimplePole_restrict_bijective h₀ h₁ hA hdet D hD hForm j (c j) V hV
          (hVj.trans inf_le_right) (hVj.trans inf_le_left))
  let : F.ReflectsIsomorphisms := inferInstanceAs
    ((SheafOfModules.toSheaf.{0} cubicAmbientScheme.ringCatSheaf).ReflectsIsomorphisms)
  exact isIso_of_reflects_iso t F

theorem witnessRelaxedFourPushforwardToOriginal_isIso : IsIso (cmp h₀ h₁ hA hdet D hD hForm) :=
  witnessRelaxedFourPushforwardToOriginal_isIso_of_outside h₀ h₁ hA hdet D hD hForm
    (witnessRelaxedFourPushforwardToOriginal_restrict_isIso_outside h₀ h₁ hA hdet D hD
      (witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm))

#print axioms witnessRelaxedFourPushforwardToOriginal_isIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
