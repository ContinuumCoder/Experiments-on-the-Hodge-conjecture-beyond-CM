import MumfordUpstream.CubicWitnessRelaxedFiveRegularComparison
import MumfordUpstream.CubicWitnessRelaxedComplementRestriction
import MumfordUpstream.CartierPoleComplementRegularMaps
import MumfordUpstream.AlgebraicExteriorPushforwardSquare
import MumfordUpstream.ExteriorComplementTopSections
import MumfordUpstream.OrdinaryDoublePoleGlobalRealization

/-! The actual global relaxed coefficient and its ordinary double-pole
pushforward define the same form on the common algebraic complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000

local instance witnessPoleComparisonMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance witnessPoleComparisonSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev X := Over.mk cubicAmbientToComplex
private abbrev C := cubicDivisorToAmbient witnessCoefficients
private abbrev hC := cartierIdealModule_isInvertible C
  (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
private abbrev V := witnessOriginalAlgebraicComplement
private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev π := (M h₀ h₁ hA hdet D hD).toBase
private abbrev Y : Over complexBase := Over.mk (π h₀ h₁ hA hdet D hD ≫ X.hom)
private abbrev p : Y h₀ h₁ hA hdet D hD ⟶ X := Over.homMk (π h₀ h₁ hA hdet D hD) rfl
private abbrev W := π h₀ h₁ hA hdet D hD ⁻¹ᵁ V
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev G := (J h₀ h₁ hA hdet D hD).ker
private abbrev I {T Z : Scheme.{0}} (i : Z ⟶ T) := SchemeIdealModule.BundleCycles.schemeIdealModule i
private abbrev Cartier {T Z : Scheme.{0}} (i : Z ⟶ T) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i
private abbrev hE := witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD
private abbrev s {T Z : Scheme.{0}} (i : Z ⟶ T) :=
  dualSectionOfHom (SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion i)

local instance witnessPoleComparisonStrictClosed : IsClosedImmersion (J h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

private theorem strictKernelInvertible (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    Invertible.Scheme.Modules.IsInvertible (I (G h₀ h₁ hA hdet D hD).subschemeι) := by
  apply cartierIdealModule_isInvertible
  intro x
  obtain ⟨U,hx,t,ht,hU⟩ := hJ x
  refine ⟨U,hx,t,ht,?_⟩
  rwa [← Scheme.Hom.ker_apply,Scheme.IdealSheafData.ker_subschemeι,Scheme.Hom.ker_apply]

def witnessPoleComplementProjection :
    Over.mk ((W h₀ h₁ hA hdet D hD).ι ≫ (Y h₀ h₁ hA hdet D hD).hom) ⟶
      Over.mk (V.ι ≫ cubicAmbientToComplex) :=
  Over.homMk (π h₀ h₁ hA hdet D hD ∣_ V)
    (morphismRestrict_ι_assoc (π h₀ h₁ hA hdet D hD) V cubicAmbientToComplex)

theorem witnessPoleComplementProjection_comm :
    cartierComplementInclusion (Y h₀ h₁ hA hdet D hD) (W h₀ h₁ hA hdet D hD) ≫
      p h₀ h₁ hA hdet D hD =
    witnessPoleComplementProjection h₀ h₁ hA hdet D hD ≫ cartierComplementInclusion X V := by
  apply Over.OverMorphism.ext
  exact (morphismRestrict_ι _ _).symm

private abbrev w₀ := witnessPoleComplementProjection h₀ h₁ hA hdet D hD
private abbrev c₀ := cartierComplementInclusion X V
private abbrev j₀ := cartierComplementInclusion (Y h₀ h₁ hA hdet D hD) (W h₀ h₁ hA hdet D hD)
private abbrev WOver := Over.mk ((W h₀ h₁ hA hdet D hD).ι ≫ (Y h₀ h₁ hA hdet D hD).hom)

def witnessRelaxedComplementPushforwardMap (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :=
  (Scheme.Modules.pushforward (π h₀ h₁ hA hdet D hD)).map
    (relaxedDoubleComplementMap (Y h₀ h₁ hA hdet D hD) (E h₀ h₁ hA hdet D hD)
      (G h₀ h₁ hA hdet D hD) (W h₀ h₁ hA hdet D hD)
      (witnessExceptionalIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)
      (witnessStrictIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)
      (hE h₀ h₁ hA hdet D hD) (strictKernelInvertible h₀ h₁ hA hdet D hD hJ) 5) ≫
  (exteriorPushforwardSquareIso (j₀ h₀ h₁ hA hdet D hD) (p h₀ h₁ hA hdet D hD)
    (w₀ h₀ h₁ hA hdet D hD) c₀ (witnessPoleComplementProjection_comm h₀ h₁ hA hdet D hD)).hom.app
      (exteriorModuleSheaf (WOver h₀ h₁ hA hdet D hD) 5)

theorem witnessRelaxedComplementPushforwardMap_eq_original (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    witnessRelaxedComplementPushforwardMap h₀ h₁ hA hdet D hD hJ =
      witnessRelaxedFivePushforwardToOriginal h₀ h₁ hA hdet D hD hJ ≫
        ordinaryDoublePoleAlgebraicComplementMap X C V witnessOriginalAlgebraicComplement_disjoint hC 5 ≫
        (Scheme.Modules.pushforward c₀.left).map
          (exteriorModuleSheafToPushforward (w₀ h₀ h₁ hA hdet D hD) 5) := by
  let U := Scheme.Modules.pushforward (π h₀ h₁ hA hdet D hD)
  let R := Scheme.Modules.restrictFunctor V.ι
  let L := witnessCompactExceptionalLogForms h₀ h₁ hA hdet D hD 5
  let v := witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD 5
  let G₀ := (G h₀ h₁ hA hdet D hD).subschemeι
  let T := tensorDoubleWithSection (s G₀) L
  let hG₀ := strictKernelInvertible h₀ h₁ hA hdet D hD hJ
  let j := j₀ h₀ h₁ hA hdet D hD
  let q := p h₀ h₁ hA hdet D hD
  let w := w₀ h₀ h₁ hA hdet D hD
  let hS := witnessPoleComplementProjection_comm h₀ h₁ hA hdet D hD
  let W₀ := W h₀ h₁ hA hdet D hD
  let C₀ := Y h₀ h₁ hA hdet D hD
  let r := regularToCartierLogModule C₀ (E h₀ h₁ hA hdet D hD).subschemeι 5
    (hE h₀ h₁ hA hdet D hD)
  let b := relaxedDoubleComplementMap C₀ (E h₀ h₁ hA hdet D hD) (G h₀ h₁ hA hdet D hD) W₀
    (witnessExceptionalIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)
    (witnessStrictIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)
    (hE h₀ h₁ hA hdet D hD) hG₀ 5
  let e := (exteriorPushforwardSquareIso j q w c₀ hS).hom.app
    (exteriorModuleSheaf (WOver h₀ h₁ hA hdet D hD) 5)
  let k := witnessRelaxedFivePushforwardToOriginal h₀ h₁ hA hdet D hD hJ
  let d := ordinaryDoublePoleAlgebraicComplementMap X C V witnessOriginalAlgebraicComplement_disjoint hC 5
  let t := (Scheme.Modules.pushforward c₀.left).map (exteriorModuleSheafToPushforward w 5)
  let : IsIso v := witnessCompactOrdinaryToExceptionalLogPushforward_isIso h₀ h₁ hA hdet D hD 5
  let : IsIso ((Scheme.Modules.restrictFunctor W₀.ι).map T) :=
    regularDoublePoleInsertion_restrict_isIso C₀ G₀ W₀
      (witnessStrictIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD) hG₀ L
  let : IsIso (R.map (U.map T)) := modulePushforwardMap_restrict_isIso
    (π h₀ h₁ hA hdet D hD) V T
  let η := v ≫ U.map T
  let : IsIso (R.map η) := by dsimp only [η]; rw [R.map_comp]; infer_instance
  change U.map b ≫ e = k ≫ d ≫ t
  apply moduleMapToOpen_ext_of_precomp V η
  have hv : v = exteriorModuleSheafToPushforward q 5 ≫ U.map r := rfl
  have h₁' : η ≫ k = tensorDoubleWithSection (s C) (exteriorModuleSheaf X 5) :=
    witnessRelaxedFivePushforwardToOriginal_regular h₀ h₁ hA hdet D hD hJ
  have h₂' : r ≫ T ≫ b = exteriorModuleSheafToPushforward j 5 :=
    relaxedDoubleComplementMap_comp_regular C₀ _ _ W₀ _ _ _ hG₀ 5
  have h₃' : tensorDoubleWithSection (s C) (exteriorModuleSheaf X 5) ≫ d =
      exteriorModuleSheafToPushforward c₀ 5 :=
    ordinaryDoublePoleAlgebraicComplementMap_comp_regular X C V witnessOriginalAlgebraicComplement_disjoint hC 5
  calc
    η ≫ U.map b ≫ e = exteriorModuleSheafToPushforward q 5 ≫ U.map (r ≫ T ≫ b) ≫ e := by
      dsimp only [η]
      rw [hv,U.map_comp,U.map_comp]
      simp only [Category.assoc]
    _ = exteriorModuleSheafToPushforward c₀ 5 ≫ t := by
      rw [h₂']; exact exteriorModuleSheafToPushforward_square j q w c₀ hS 5
    _ = η ≫ k ≫ d ≫ t := by rw [reassoc_of% h₁',reassoc_of% h₃']

#print axioms witnessRelaxedComplementPushforwardMap_eq_original

/-- Pull the original algebraic pole section back to the common complement. -/
abbrev witnessRelaxedFiveOriginalAlgebraicPullback (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (u : Γ(witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD,⊤)) :=
  (exteriorModuleSheafToPushforward (w₀ h₀ h₁ hA hdet D hD) 5).app ⊤
    (ordinaryDoublePoleGlobalAlgebraic X C V witnessOriginalAlgebraicComplement_disjoint hC 5
      (witnessRelaxedFiveGlobalToOriginal h₀ h₁ hA hdet D hD hJ u))

theorem witnessRelaxedFiveComplementAlgebraic_readout (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (u : Γ(witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD,⊤)) :
    (witnessRelaxedFiveComplementIso h₀ h₁ hA hdet D hD hJ).hom.app ⊤
      ((witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD).val.map (homOfLE le_top).op u) =
    witnessRelaxedFiveOriginalAlgebraicPullback h₀ h₁ hA hdet D hD hJ u := by
  let L := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
  let W₀ := W h₀ h₁ hA hdet D hD
  let C₀ := Y h₀ h₁ hA hdet D hD
  let j := j₀ h₀ h₁ hA hdet D hD
  let q := p h₀ h₁ hA hdet D hD
  let w := w₀ h₀ h₁ hA hdet D hD
  let hS := witnessPoleComplementProjection_comm h₀ h₁ hA hdet D hD
  let T := exteriorModuleSheaf (WOver h₀ h₁ hA hdet D hD) 5
  let N := witnessOriginalDoublePoleModule
  let b := relaxedDoubleComplementMap C₀ (E h₀ h₁ hA hdet D hD) (G h₀ h₁ hA hdet D hD) W₀
    (witnessExceptionalIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)
    (witnessStrictIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)
    (hE h₀ h₁ hA hdet D hD) (strictKernelInvertible h₀ h₁ hA hdet D hD hJ) 5
  let e := (exteriorPushforwardSquareIso j q w c₀ hS).hom.app T
  let k := witnessRelaxedFivePushforwardToOriginal h₀ h₁ hA hdet D hD hJ
  let d := ordinaryDoublePoleAlgebraicComplementMap X C V witnessOriginalAlgebraicComplement_disjoint hC 5
  let a := exteriorModuleSheafToPushforward w 5
  have hEq := ConcreteCategory.congr_hom
    (congrArg (fun m => m.app ⊤) (witnessRelaxedComplementPushforwardMap_eq_original h₀ h₁ hA hdet D hD hJ)) u
  change e.app ⊤ (b.app ⊤ u) = a.app ⊤ (d.app ⊤ (k.app ⊤ u)) at hEq
  have he : e.app ⊤ (b.app ⊤ u) = b.app ⊤ u := exteriorPushforwardSquareIso_hom_app_top j q w c₀ hS T _
  have hb := moduleOpenAdjunct_app_top W₀
    (witnessRelaxedFiveComplementIso h₀ h₁ hA hdet D hD hJ).hom u
  have hd := moduleOpenAdjunct_app_top V
    (ordinaryDoublePoleComplementIso X C V witnessOriginalAlgebraicComplement_disjoint hC 5).hom
    (k.app ⊤ u)
  have hk : witnessRelaxedFiveGlobalToOriginal h₀ h₁ hA hdet D hD hJ u = k.app ⊤ u := by
    change k.app ⊤ (L.val.map (𝟙 (op (⊤ : (M h₀ h₁ hA hdet D hD).globalModel.Opens))) u) = _
    rw [L.val.map_id]
    rfl
  unfold witnessRelaxedFiveOriginalAlgebraicPullback
  rw [hk]
  exact hb.symm.trans (he.symm.trans (hEq.trans (congrArg (a.app ⊤) hd)))

#print axioms witnessRelaxedFiveComplementAlgebraic_readout

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
