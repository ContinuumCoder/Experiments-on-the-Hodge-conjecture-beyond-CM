import MumfordUpstream.CubicWitnessRelaxedDerivedOpen
import MumfordUpstream.TopologicalCochainPushforward
import MumfordUpstream.HolomorphicTopDegreeSheaf
import MumfordUpstream.OrdinaryExteriorTwoTerm
import MumfordUpstream.ExteriorModuleDeRhamPullback
import OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.HolomorphicSheafMap
import OAI.AlgebraicGeometry.Comparison.Betti.Sheaf.CochainPullback
import OAI.AlgebraicGeometry.Comparison.Betti.Module.Normalization

/-! Ordinary exterior forms on the compact modification map to the
holomorphic de Rham complex of its actual analytic common complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.TopologicalCochainPushforward MumfordUpstream.HolomorphicTopDegreeSheaf
open MumfordUpstream.OrdinaryExteriorTwoTerm
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Thom.Affine.DimensionBridge.Constructions
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5200000
set_option maxRecDepth 12000

private abbrev A := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev pc {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward C f
private abbrev pa {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward A f

local instance regularPushforwardZero {X Y : TopCat.{0}} (f : X ⟶ Y) : (pc f).PreservesZeroMorphisms := ⟨by intros; rfl⟩
local instance regularAdditivePushforwardZero {X Y : TopCat.{0}} (f : X ⟶ Y) : (pa f).PreservesZeroMorphisms := ⟨by intros; rfl⟩
local instance regularForgetZero (X : TopCat.{0}) : (complexSheafUnderlying X).PreservesZeroMorphisms := ⟨by intros; rfl⟩

private abbrev pcNat {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  letI : (pc f).PreservesZeroMorphisms := regularPushforwardZero f
  (pc f).mapHomologicalComplex (.up ℕ)
private abbrev paNat {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  letI : (pa f).PreservesZeroMorphisms := regularAdditivePushforwardZero f
  (pa f).mapHomologicalComplex (.up ℕ)
private abbrev paInt {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  letI : (pa f).PreservesZeroMorphisms := regularAdditivePushforwardZero f
  (pa f).mapHomologicalComplex (.up ℤ)
private abbrev forgetNat (X : TopCat.{0}) :=
  letI : (complexSheafUnderlying X).PreservesZeroMorphisms := regularForgetZero X
  (complexSheafUnderlying X).mapHomologicalComplex (.up ℕ)

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev W := Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) ⊤
private abbrev T := TopCat.of (↥(W h₀ h₁ hA hdet D hD))
private abbrev F := RegularSmoothness.NativeModel (U h₀ h₁ hA hdet D hD)
private abbrev i := witnessModificationComplementInclusion h₀ h₁ hA hdet D hD
private abbrev j := (i h₀ h₁ hA hdet D hD).left.base
private abbrev f := witnessCommonComplementToZariski h₀ h₁ hA hdet D hD
private abbrev a := Analytification.Base.analytificationMap (U h₀ h₁ hA hdet D hD)
private abbrev p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD

private def topInclusion :
    T h₀ h₁ hA hdet D hD ⟶ TopCat.of (schemeComplexPoints (U h₀ h₁ hA hdet D hD)) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private abbrev g := topInclusion h₀ h₁ hA hdet D hD
private abbrev H := Holomorphic.SheafComplex.sheafComplex (F h₀ h₁ hA hdet D hD) (T h₀ h₁ hA hdet D hD)
private abbrev L := additiveHolomorphicPlus (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD)
private abbrev Y₀ := (Y h₀ h₁ hA hdet D hD).left.toTopCat

private theorem factorMap : (g h₀ h₁ hA hdet D hD ≫ a h₀ h₁ hA hdet D hD) ≫ j h₀ h₁ hA hdet D hD =
    f h₀ h₁ hA hdet D hD := by
  rw [Category.assoc]
  rfl

private def ordinaryOpenHolomorphicSheaf :
    Algebraic.Sheaves.algebraicDeRhamSheafComplex (U h₀ h₁ hA hdet D hD) ⟶
      (pcNat (g h₀ h₁ hA hdet D hD ≫ a h₀ h₁ hA hdet D hD)).obj
        (H h₀ h₁ hA hdet D hD) := by
  let h := (contMDiff_subtype_val (U := W h₀ h₁ hA hdet D hD) (I := 𝓘(ℂ, F h₀ h₁ hA hdet D hD)) (n := ∞))
  let m := holomorphicSheafDirectPullback (Subtype.val : T h₀ h₁ hA hdet D hD → _) h
  let a₀ := a h₀ h₁ hA hdet D hD
  let C₀ := H h₀ h₁ hA hdet D hD
  exact Algebraic.HolomorphicSheafMap.algebraicToHolomorphicSheafMap (U h₀ h₁ hA hdet D hD) ≫
    (pcNat a₀).map m ≫
    (pushforwardCochainComposition (g h₀ h₁ hA hdet D hD) a₀ C₀).hom

private def ordinaryCompactHolomorphicSheaf :
    Algebraic.Sheaves.algebraicDeRhamSheafComplex (Y h₀ h₁ hA hdet D hD) ⟶
      (pcNat (f h₀ h₁ hA hdet D hD)).obj (H h₀ h₁ hA hdet D hD) := by
  let i₀ := i h₀ h₁ hA hdet D hD
  let j₀ := j h₀ h₁ hA hdet D hD
  let k := g h₀ h₁ hA hdet D hD ≫ a h₀ h₁ hA hdet D hD
  let K := H h₀ h₁ hA hdet D hD
  let e := pushforwardCochainComposition k j₀ K
  exact Sheaf.CochainPullback.deRhamSheafDirectImage i₀ ≫
    (pcNat j₀).map (ordinaryOpenHolomorphicSheaf h₀ h₁ hA hdet D hD) ≫
    e.hom ≫ eqToHom (congrArg (fun d => (pcNat d).obj K)
      (factorMap h₀ h₁ hA hdet D hD))

private abbrev K₀ :=
  (paNat (f h₀ h₁ hA hdet D hD)).obj ((forgetNat (T h₀ h₁ hA hdet D hD)).obj (H h₀ h₁ hA hdet D hD))

private def ordinaryCompactHolomorphicAdditive :
    (forgetNat (Y₀ h₀ h₁ hA hdet D hD)).obj
      (Algebraic.Sheaves.algebraicDeRhamSheafComplex (Y h₀ h₁ hA hdet D hD)) ⟶
    K₀ h₀ h₁ hA hdet D hD :=
  (forgetNat (Y₀ h₀ h₁ hA hdet D hD)).map
    (ordinaryCompactHolomorphicSheaf h₀ h₁ hA hdet D hD) ≫
    (underlyingPushforwardCochain (f h₀ h₁ hA hdet D hD) (H h₀ h₁ hA hdet D hD)).hom

private abbrev k := g h₀ h₁ hA hdet D hD ≫ a h₀ h₁ hA hdet D hD
private abbrev H₁ := ((forgetNat (T h₀ h₁ hA hdet D hD)).obj (H h₀ h₁ hA hdet D hD))
private abbrev Qo := (paNat (k h₀ h₁ hA hdet D hD)).obj (H₁ h₀ h₁ hA hdet D hD)

abbrev witnessCommonOpenAnalyticToZariski :=
  k h₀ h₁ hA hdet D hD

theorem witnessCommonOpenAnalyticToZariski_factors :
    witnessCommonOpenAnalyticToZariski h₀ h₁ hA hdet D hD ≫
      (witnessModificationComplementInclusion h₀ h₁ hA hdet D hD).left.base =
    witnessCommonComplementToZariski h₀ h₁ hA hdet D hD :=
  factorMap h₀ h₁ hA hdet D hD

/-- Ordinary forms on the algebraic complement map to the ordinary
holomorphic forms on its analytic top open. -/
def witnessOpenAnalyticExteriorMap (n : ℕ) :
    (SheafOfModules.toSheaf (U h₀ h₁ hA hdet D hD).left.ringCatSheaf).obj
      (exteriorModuleSheaf (U h₀ h₁ hA hdet D hD) n) ⟶
      (Qo h₀ h₁ hA hdet D hD).X n :=
  (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso (U h₀ h₁ hA hdet D hD) n).hom ≫
    ((forgetNat (TopCat.of (U h₀ h₁ hA hdet D hD).left)).map
      (ordinaryOpenHolomorphicSheaf h₀ h₁ hA hdet D hD)).f n ≫
    (underlyingPushforwardCochain (k h₀ h₁ hA hdet D hD) (H h₀ h₁ hA hdet D hD)).hom.f n

private abbrev fullModel := F h₀ h₁ hA hdet D hD
private abbrev fullPoints := TopCat.of (schemeComplexPoints (U h₀ h₁ hA hdet D hD))
private abbrev holomorphicTopIncl :=
  holomorphicSheafDirectPullback (Subtype.val : (W h₀ h₁ hA hdet D hD) →
    schemeComplexPoints (U h₀ h₁ hA hdet D hD))
    (contMDiff_subtype_val (I := 𝓘(ℂ,fullModel h₀ h₁ hA hdet D hD)) (n := ∞))

def witnessFullComplementAnalyticExteriorMap (n : ℕ) :=
  (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso (U h₀ h₁ hA hdet D hD) n).hom ≫
    (complexSheafUnderlying (TopCat.of (U h₀ h₁ hA hdet D hD).left)).map
      ((Algebraic.HolomorphicSheafMap.algebraicToHolomorphicSheafMap (U h₀ h₁ hA hdet D hD)).f n)

theorem witnessOpenAnalyticExteriorMap_factor (n : ℕ) :
    witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD n =
      witnessFullComplementAnalyticExteriorMap h₀ h₁ hA hdet D hD n ≫
        (pa (a h₀ h₁ hA hdet D hD)).map
          ((complexSheafUnderlying (fullPoints h₀ h₁ hA hdet D hD)).map
            ((holomorphicTopIncl h₀ h₁ hA hdet D hD).f n)) ≫
        (additivePushforwardComposition (g h₀ h₁ hA hdet D hD) (a h₀ h₁ hA hdet D hD)).hom.app
          ((H₁ h₀ h₁ hA hdet D hD).X n) := by
  simp only [witnessOpenAnalyticExteriorMap,witnessFullComplementAnalyticExteriorMap,ordinaryOpenHolomorphicSheaf,
    Functor.mapHomologicalComplex_map_f,HomologicalComplex.comp_f,Functor.map_comp,Category.assoc]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext O
  apply ConcreteCategory.hom_ext
  intro x
  rfl

abbrev witnessAnalyticTopPreimage :=
  (Opens.map (g h₀ h₁ hA hdet D hD)).obj (W h₀ h₁ hA hdet D hD)

theorem witnessOpenAnalyticExteriorMap_section (q : ℕ) (O : (U h₀ h₁ hA hdet D hD).left.Opens)
    (s₀ : Γ(exteriorModuleSheaf (U h₀ h₁ hA hdet D hD) q,O)) :
    (witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD q).hom.app (op O) s₀ =
      let Z := Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) O
      let V := (Opens.map (g h₀ h₁ hA hdet D hD)).obj Z
      let F₀ := F h₀ h₁ hA hdet D hD
      let a : ↥V → ↥Z := fun x => ⟨x.val.val,x.property⟩
      let ha : ContMDiff 𝓘(ℂ,F₀) 𝓘(ℂ,F₀) ∞ a := by
        rw [← ContMDiff.subtypeVal_comp_iff]
        change ContMDiff 𝓘(ℂ,F₀) 𝓘(ℂ,F₀) ∞ (fun x : V =>
          (x.val.val : schemeComplexPoints (U h₀ h₁ hA hdet D hD)))
        have h₁ := contMDiff_subtype_val (U := W h₀ h₁ hA hdet D hD) (I := 𝓘(ℂ,F₀)) (n := ∞)
        have h₂ := contMDiff_subtype_val (U := V) (I := 𝓘(ℂ,F₀)) (n := ∞)
        exact h₁.comp h₂
      (Holomorphic.SheafSections.holomorphicSheafSectionIso F₀ (T h₀ h₁ hA hdet D hD) V q).hom
        (Holomorphic.HolomorphicPullback.pullback a ha q
          ((AnalytifiedForm.exteriorToHolomorphicModuleSheafMap (U h₀ h₁ hA hdet D hD) q).app O s₀)) := by
  dsimp only
  let U₀ := U h₀ h₁ hA hdet D hD
  let F₀ := F h₀ h₁ hA hdet D hD
  let W₀ := W h₀ h₁ hA hdet D hD
  let Z := Open.AffineIsoEvaluation.analyticOpen U₀ O
  let hf := contMDiff_subtype_val (U := W₀) (I := 𝓘(ℂ,F₀)) (n := ∞)
  let m := holomorphicSheafDirectPullback (Subtype.val : W₀ → schemeComplexPoints U₀) hf
  let E₀ := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso U₀ q
  let a := (Algebraic.HolomorphicSheafMap.algebraicToHolomorphicSheafMap U₀).f q
  let z := (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap U₀ q).app O s₀
  let E₁ := Holomorphic.ImageForget.zariskiHolomorphicModuleForgetIso U₀ q
  have h := congrArg (fun t => t.hom.app (op O) s₀)
    (Module.Normalization.exteriorToHolomorphicModuleSheafMap_forget U₀ q)
  change a.hom.app (op O) (E₀.hom.hom.app (op O) s₀) = E₁.hom.hom.app (op O) z at h
  have hz := Holomorphic.ImageForget.zariskiHolomorphicModuleForgetIso_apply U₀ O q z
  change (m.f q).hom.app (op Z) (a.hom.app (op O) (E₀.hom.hom.app (op O) s₀)) = _
  rw [h,hz]
  exact holomorphicSheafDirectPullback_app (Subtype.val : W₀ → schemeComplexPoints U₀) hf Z q z

theorem witnessAnalyticTopPreimage_eq_top :
    witnessAnalyticTopPreimage h₀ h₁ hA hdet D hD = ⊤ := by
  ext x
  exact ⟨fun _ => trivial, fun _ => x.property⟩

/-- Evaluation of the genuine common-open exterior comparison at the
top open is analytification of the input followed by the ordinary
holomorphic pullback on the analytic open. -/
theorem witnessOpenAnalyticExteriorMap_top (q : ℕ)
    (s₀ : Γ(exteriorModuleSheaf (U h₀ h₁ hA hdet D hD) q,⊤)) :
    (witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD q).hom.app (op ⊤) s₀ =
      let V := witnessAnalyticTopPreimage h₀ h₁ hA hdet D hD
      let F₀ := F h₀ h₁ hA hdet D hD
      (Holomorphic.SheafSections.holomorphicSheafSectionIso F₀ (T h₀ h₁ hA hdet D hD) V q).hom
        (Holomorphic.HolomorphicPullback.pullback
          (Subtype.val : (↥V) → T h₀ h₁ hA hdet D hD)
          (contMDiff_subtype_val (I := 𝓘(ℂ,F₀)) (n := ∞)) q
          ((AnalytifiedForm.exteriorToHolomorphicModuleSheafMap (U h₀ h₁ hA hdet D hD) q).app ⊤ s₀)) := by
  dsimp only
  let U₀ := U h₀ h₁ hA hdet D hD
  let F₀ := F h₀ h₁ hA hdet D hD
  let W₀ := W h₀ h₁ hA hdet D hD
  let hf := contMDiff_subtype_val (U := W₀) (I := 𝓘(ℂ,F₀)) (n := ∞)
  let m := holomorphicSheafDirectPullback (Subtype.val : W₀ → schemeComplexPoints U₀) hf
  let E₀ := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso U₀ q
  let a := (Algebraic.HolomorphicSheafMap.algebraicToHolomorphicSheafMap U₀).f q
  let z := (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap U₀ q).app ⊤ s₀
  let E₁ := Holomorphic.ImageForget.zariskiHolomorphicModuleForgetIso U₀ q
  let A₀ := complexSheafUnderlying (TopCat.of U₀.left)
  have h := congrArg (fun t => t.hom.app (op ⊤) s₀)
    (Module.Normalization.exteriorToHolomorphicModuleSheafMap_forget U₀ q)
  change a.hom.app (op ⊤) (E₀.hom.hom.app (op ⊤) s₀) = E₁.hom.hom.app (op ⊤) z at h
  have hz := Holomorphic.ImageForget.zariskiHolomorphicModuleForgetIso_apply U₀ ⊤ q z
  change (m.f q).hom.app (op W₀) (a.hom.app (op ⊤) (E₀.hom.hom.app (op ⊤) s₀)) = _
  rw [h,hz]
  exact holomorphicSheafDirectPullback_app (Subtype.val : W₀ → schemeComplexPoints U₀) hf W₀ q z

private def analyticExteriorPushforwardFactor (n : ℕ) :
    (pa (j h₀ h₁ hA hdet D hD)).obj ((Qo h₀ h₁ hA hdet D hD).X n) ⟶
      (K₀ h₀ h₁ hA hdet D hD).X n :=
  (additivePushforwardComposition (k h₀ h₁ hA hdet D hD) (j h₀ h₁ hA hdet D hD)).hom.app
      ((H₁ h₀ h₁ hA hdet D hD).X n) ≫
    (complexSheafUnderlying (Y₀ h₀ h₁ hA hdet D hD)).map
      ((eqToHom (congrArg (fun u => (pcNat u).obj (H h₀ h₁ hA hdet D hD))
        (factorMap h₀ h₁ hA hdet D hD))).f n)

private theorem holomorphicDirectTransport_forget {Z Y : TopCat.{0}} {p r : Z ⟶ Y}
    (h : p = r) (K : CochainComplex (TopCat.Sheaf C Z) ℕ) (n : ℕ) :
    (complexSheafUnderlying Y).map
      ((eqToHom (congrArg (fun u => (pcNat u).obj K) h)).f n) =
      eqToHom (congrArg (fun u => (pa u).obj
        ((complexSheafUnderlying Z).obj (K.X n))) h) := by
  subst r
  simp
  rfl

theorem witnessAnalyticExteriorPushforwardFactor_eq (n : ℕ) :
    analyticExteriorPushforwardFactor h₀ h₁ hA hdet D hD n =
      (additivePushforwardComposition (k h₀ h₁ hA hdet D hD) (j h₀ h₁ hA hdet D hD) ≪≫
        eqToIso (congrArg (fun u => pa u) (factorMap h₀ h₁ hA hdet D hD))).hom.app
        ((H₁ h₀ h₁ hA hdet D hD).X n) := by
  unfold analyticExteriorPushforwardFactor
  let Z := T h₀ h₁ hA hdet D hD
  let Y' := Y₀ h₀ h₁ hA hdet D hD
  let p := k h₀ h₁ hA hdet D hD ≫ j h₀ h₁ hA hdet D hD
  let r := f h₀ h₁ hA hdet D hD
  let h : p = r := factorMap h₀ h₁ hA hdet D hD
  let Q := H h₀ h₁ hA hdet D hD
  let c := (additivePushforwardComposition (k h₀ h₁ hA hdet D hD) (j h₀ h₁ hA hdet D hD)).hom.app
    ((H₁ h₀ h₁ hA hdet D hD).X n)
  exact congrArg (c ≫ ·) (holomorphicDirectTransport_forget (Z := Z) (Y := Y') (p := p) (r := r) h Q n)

private theorem ordinaryCompactHolomorphicAdditive_app (n : ℕ) :
    (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso (Y h₀ h₁ hA hdet D hD) n).hom ≫
        (ordinaryCompactHolomorphicAdditive h₀ h₁ hA hdet D hD).f n =
    (SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf).map
        (exteriorModuleSheafToPushforward (i h₀ h₁ hA hdet D hD) n) ≫
      (pa (j h₀ h₁ hA hdet D hD)).map (witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD n) ≫
      analyticExteriorPushforwardFactor h₀ h₁ hA hdet D hD n := by
  let I₀ := i h₀ h₁ hA hdet D hD
  let j₀ := j h₀ h₁ hA hdet D hD
  let a₀ := ordinaryOpenHolomorphicSheaf h₀ h₁ hA hdet D hD
  let P := pa j₀
  let F := complexSheafUnderlying (Y₀ h₀ h₁ hA hdet D hD)
  let E₀ := (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso (Y h₀ h₁ hA hdet D hD) n).hom
  let E₁ := (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso (U h₀ h₁ hA hdet D hD) n).hom
  let B := (SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf).map
    (exteriorModuleSheafToPushforward I₀ n)
  let u := (Sheaf.CochainPullback.deRhamSheafDirectImage I₀).f n
  have h₁' : E₀ ≫ F.map u = B ≫ P.map E₁ := exteriorModuleSheafToPushforward_forget I₀ n
  simp only [ordinaryCompactHolomorphicAdditive,ordinaryCompactHolomorphicSheaf,
    witnessOpenAnalyticExteriorMap,analyticExteriorPushforwardFactor,
    HomologicalComplex.comp_f,Functor.mapHomologicalComplex_map_f,Functor.map_comp,
    Category.assoc]
  change E₀ ≫ F.map u ≫ P.map ((complexSheafUnderlying _).map (a₀.f n)) ≫ _ =
    B ≫ P.map E₁ ≫ P.map ((complexSheafUnderlying _).map (a₀.f n)) ≫ _
  rw [reassoc_of% h₁']
  rfl

theorem witnessModificationComplementModel_finrank : Module.finrank ℂ (F h₀ h₁ hA hdet D hD) = 5 := by
  let V := U h₀ h₁ hA hdet D hD
  let j₀ := p h₀ h₁ hA hdet D hD
  let : IsIso j₀.left := inferInstanceAs (IsIso ((Over.forget _).map j₀))
  let : IsOpenImmersion j₀.left := inferInstance
  let : LocallyOfFiniteType V.hom := inferInstanceAs (LocallyOfFiniteType V.hom)
  change Module.finrank ℂ (Fin (OAI.AlgebraicGeometry.Betti.AffineDimension.Realization.functionFieldDifferentialDimension V.hom) → ℂ) = _
  rw [Module.finrank_pi,Fintype.card_fin,← TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension]
  rw [← Over.w j₀,OpenFunctionField.schemeTranscendenceDimension_openImmersion]
  rw [TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension]
  have h := witnessOriginalComplementModel_finrank
  change Module.finrank ℂ (Fin (OAI.AlgebraicGeometry.Betti.AffineDimension.Realization.functionFieldDifferentialDimension
    witnessOriginalComplementOver.hom) → ℂ) = 5 at h
  rwa [Module.finrank_pi,Fintype.card_fin] at h

private theorem oppositeHolomorphicDegreeZero : IsZero ((K₀ h₀ h₁ hA hdet D hD).X 6) := by
  let T₀ := T h₀ h₁ hA hdet D hD
  let F₀ := F h₀ h₁ hA hdet D hD
  let : FiniteDimensional ℝ F₀ := inferInstanceAs (FiniteDimensional ℝ (Fin _ → ℂ))
  let : FiniteDimensional ℂ F₀ := inferInstanceAs (FiniteDimensional ℂ (Fin _ → ℂ))
  have h : Module.finrank ℂ F₀ < 6 := by rw [witnessModificationComplementModel_finrank h₀ h₁ hA hdet D hD]; decide
  letI : (pa (f h₀ h₁ hA hdet D hD)).PreservesZeroMorphisms := regularAdditivePushforwardZero (f h₀ h₁ hA hdet D hD)
  letI : (complexSheafUnderlying T₀).PreservesZeroMorphisms := regularForgetZero T₀
  exact (pa (f h₀ h₁ hA hdet D hD)).map_isZero
    ((complexSheafUnderlying T₀).map_isZero (holomorphicSheafComplex_term_isZero F₀ T₀ h))

private def additiveHolomorphicDirectExtension :
    (K₀ h₀ h₁ hA hdet D hD).extend E ≅
      (paInt (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj := by
  let P := pa (f h₀ h₁ hA hdet D hD)
  let U₀ := complexSheafUnderlying (T h₀ h₁ hA hdet D hD)
  let H₀ := H h₀ h₁ hA hdet D hD
  letI : P.Additive := ⟨by intros; rfl⟩
  letI : U₀.Additive := complexSheafUnderlying_additive _
  letI : P.PreservesZeroMorphisms := regularAdditivePushforwardZero (f h₀ h₁ hA hdet D hD)
  letI : U₀.PreservesZeroMorphisms := regularForgetZero (T h₀ h₁ hA hdet D hD)
  exact (Complex.Extension.mapExtendIso P E ((U₀.mapHomologicalComplex (.up ℕ)).obj H₀)).symm ≪≫
    (P.mapHomologicalComplex (.up ℤ)).mapIso (Complex.Extension.mapExtendIso U₀ E H₀).symm

def witnessOrdinaryTwoTermToAnalyticCommonOpen :
    (twoTerm (ordinaryExteriorDifferential (Y h₀ h₁ hA hdet D hD) 4) 5).obj ⟶
      (paInt (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj :=
  ordinaryExteriorTwoTermMap (Y h₀ h₁ hA hdet D hD) (K₀ h₀ h₁ hA hdet D hD)
    (ordinaryCompactHolomorphicAdditive h₀ h₁ hA hdet D hD) (oppositeHolomorphicDegreeZero h₀ h₁ hA hdet D hD) ≫
    (additiveHolomorphicDirectExtension h₀ h₁ hA hdet D hD).hom

/-- The degree-five coefficient of the actual map is obtained by ordinary
exterior restriction, analytification and restriction to the analytic top open. -/
def witnessOrdinaryAnalyticTopCoefficient :
    (SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf).obj
        (exteriorModuleSheaf (Y h₀ h₁ hA hdet D hD) 5) ⟶
      ((paInt (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj).X 5 :=
  ordinaryExteriorMappedTerm (Y h₀ h₁ hA hdet D hD) (K₀ h₀ h₁ hA hdet D hD)
    (ordinaryCompactHolomorphicAdditive h₀ h₁ hA hdet D hD) 5 ≫
      (additiveHolomorphicDirectExtension h₀ h₁ hA hdet D hD).hom.f 5

def witnessOrdinaryAnalyticPreviousCoefficient :
    (SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf).obj
        (exteriorModuleSheaf (Y h₀ h₁ hA hdet D hD) 4) ⟶
      ((paInt (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj).X 4 :=
  ordinaryExteriorMappedTerm (Y h₀ h₁ hA hdet D hD) (K₀ h₀ h₁ hA hdet D hD)
    (ordinaryCompactHolomorphicAdditive h₀ h₁ hA hdet D hD) 4 ≫
      (additiveHolomorphicDirectExtension h₀ h₁ hA hdet D hD).hom.f 4

theorem witnessOrdinaryTwoTermToAnalyticCommonOpen_previousTerm :
    (witnessOrdinaryTwoTermToAnalyticCommonOpen h₀ h₁ hA hdet D hD).f 4 =
      (MumfordUpstream.TwoTermResidueSequence.twoTermPreviousTermIso
        (ordinaryExteriorDifferential (Y h₀ h₁ hA hdet D hD) 4) 5).hom ≫
      witnessOrdinaryAnalyticPreviousCoefficient h₀ h₁ hA hdet D hD := by
  unfold witnessOrdinaryTwoTermToAnalyticCommonOpen witnessOrdinaryAnalyticPreviousCoefficient
  rw [HomologicalComplex.comp_f,ordinaryExteriorTwoTermMap_previous_f,Category.assoc]

theorem witnessOrdinaryTwoTermToAnalyticCommonOpen_lastTerm :
    ((lastTermInclusion (ordinaryExteriorDifferential (Y h₀ h₁ hA hdet D hD) 4) 5).hom ≫
      witnessOrdinaryTwoTermToAnalyticCommonOpen h₀ h₁ hA hdet D hD).f 5 =
      (singleObjXSelf (.up ℤ) 5
        ((SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf).obj
          (exteriorModuleSheaf (Y h₀ h₁ hA hdet D hD) 5))).hom ≫
        witnessOrdinaryAnalyticTopCoefficient h₀ h₁ hA hdet D hD := by
  let Y₁ := Y h₀ h₁ hA hdet D hD
  let Q := K₀ h₀ h₁ hA hdet D hD
  let m := ordinaryCompactHolomorphicAdditive h₀ h₁ hA hdet D hD
  let h₆ := oppositeHolomorphicDegreeZero h₀ h₁ hA hdet D hD
  let e := additiveHolomorphicDirectExtension h₀ h₁ hA hdet D hD
  let i := (lastTermInclusion (ordinaryExteriorDifferential Y₁ 4) 5).hom
  change (i ≫ ordinaryExteriorTwoTermMap Y₁ Q m h₆ ≫ e.hom).f 5 =
    (singleObjXSelf (.up ℤ) 5 _).hom ≫ (ordinaryExteriorMappedTerm Y₁ Q m 5 ≫ e.hom.f 5)
  rw [← Category.assoc i,HomologicalComplex.comp_f,ordinaryExteriorTwoTermMap_lastTerm_f,Category.assoc]

/-- The last coefficient of the compact comparison is the actual
exterior restriction followed by the same holomorphic map on the open. -/
def witnessOpenAnalyticTopToCompact :
    (pa (j h₀ h₁ hA hdet D hD)).obj ((Qo h₀ h₁ hA hdet D hD).X 5) ⟶
      ((paInt (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj).X 5 :=
  analyticExteriorPushforwardFactor h₀ h₁ hA hdet D hD 5 ≫
    ((K₀ h₀ h₁ hA hdet D hD).extendXIso E (show E.f (5 : ℕ) = (5 : ℤ) by decide)).inv ≫
    (additiveHolomorphicDirectExtension h₀ h₁ hA hdet D hD).hom.f 5

def witnessAnalyticTopDegreeRead :
    ((paInt (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj).X 5 ⟶
      (K₀ h₀ h₁ hA hdet D hD).X 5 :=
  (pa (f h₀ h₁ hA hdet D hD)).map ((complexSheafUnderlying (T h₀ h₁ hA hdet D hD)).map
    ((H h₀ h₁ hA hdet D hD).extendXIso E (show E.f (5 : ℕ) = (5 : ℤ) by decide)).hom)

def witnessOrdinaryAnalyticDegreeRead (q : ℕ) :
    ((paInt (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj).X (q : ℤ) ⟶
      (K₀ h₀ h₁ hA hdet D hD).X q :=
  (pa (f h₀ h₁ hA hdet D hD)).map ((complexSheafUnderlying (T h₀ h₁ hA hdet D hD)).map
    ((H h₀ h₁ hA hdet D hD).extendXIso E (show E.f q = (q : ℤ) by simp [E])).hom)

private theorem ordinaryAnalyticDegreeRead_comp (q : ℕ) :
    ((K₀ h₀ h₁ hA hdet D hD).extendXIso E (show E.f q = (q : ℤ) by simp [E])).inv ≫
      (additiveHolomorphicDirectExtension h₀ h₁ hA hdet D hD).hom.f (q : ℤ) ≫
      witnessOrdinaryAnalyticDegreeRead h₀ h₁ hA hdet D hD q = 𝟙 _ := by
  let P := pa (f h₀ h₁ hA hdet D hD)
  let U₀ := complexSheafUnderlying (T h₀ h₁ hA hdet D hD)
  let H₀ := H h₀ h₁ hA hdet D hD
  let : P.Additive := ⟨by intros; rfl⟩
  let : U₀.Additive := complexSheafUnderlying_additive _
  let : P.PreservesZeroMorphisms := regularAdditivePushforwardZero (f h₀ h₁ hA hdet D hD)
  let : U₀.PreservesZeroMorphisms := regularForgetZero (T h₀ h₁ hA hdet D hD)
  let H₁ := (U₀.mapHomologicalComplex (.up ℕ)).obj H₀
  let a := Complex.Extension.mapExtendIso P E H₁
  let b := Complex.Extension.mapExtendIso U₀ E H₀
  let h : E.f q = (q : ℤ) := by simp [E]
  let eK := (K₀ h₀ h₁ hA hdet D hD).extendXIso E h
  let eU := H₁.extendXIso E h
  let eH := H₀.extendXIso E h
  have ha : a.hom.f (q : ℤ) ≫ eK.hom = P.map eU.hom :=
    ResolutionMapExtension.Complex.mapExtendIso_hom_f P E H₁ h
  have hb : b.hom.f (q : ℤ) ≫ eU.hom = U₀.map eH.hom :=
    ResolutionMapExtension.Complex.mapExtendIso_hom_f U₀ E H₀ h
  have ha' : a.inv.f (q : ℤ) ≫ a.hom.f (q : ℤ) = 𝟙 _ :=
    congrArg (fun (m : (K₀ h₀ h₁ hA hdet D hD).extend E ⟶
      (K₀ h₀ h₁ hA hdet D hD).extend E) => m.f (q : ℤ)) a.inv_hom_id
  have hb' : b.inv.f (q : ℤ) ≫ b.hom.f (q : ℤ) = 𝟙 _ :=
    congrArg (fun (m : H₁.extend E ⟶ H₁.extend E) => m.f (q : ℤ)) b.inv_hom_id
  have haInv : a.inv.f (q : ℤ) ≫ P.map eU.hom = eK.hom := by
    rw [← ha,← Category.assoc,ha',Category.id_comp]
  have hbInv : b.inv.f (q : ℤ) ≫ U₀.map eH.hom = eU.hom := by
    rw [← hb,← Category.assoc,hb',Category.id_comp]
  change eK.inv ≫ (a.inv.f (q : ℤ) ≫ P.map (b.inv.f (q : ℤ))) ≫ P.map (U₀.map eH.hom) = _
  simp only [Category.assoc]
  rw [← P.map_comp,hbInv,haInv,eK.inv_hom_id]

def witnessOrdinaryAnalyticNativeCoefficient (q : ℕ) :=
  (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso (Y h₀ h₁ hA hdet D hD) q).hom ≫
      (ordinaryCompactHolomorphicAdditive h₀ h₁ hA hdet D hD).f q

theorem witnessOrdinaryAnalyticNativeCoefficient_eq_open (q : ℕ) :
    witnessOrdinaryAnalyticNativeCoefficient h₀ h₁ hA hdet D hD q =
      (SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf).map
        (exteriorModuleSheafToPushforward (i h₀ h₁ hA hdet D hD) q) ≫
      (pa (j h₀ h₁ hA hdet D hD)).map (witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD q) ≫
      analyticExteriorPushforwardFactor h₀ h₁ hA hdet D hD q :=
  ordinaryCompactHolomorphicAdditive_app h₀ h₁ hA hdet D hD q

theorem witnessOrdinaryAnalyticTopCoefficient_read :
    witnessOrdinaryAnalyticTopCoefficient h₀ h₁ hA hdet D hD ≫
      witnessOrdinaryAnalyticDegreeRead h₀ h₁ hA hdet D hD 5 =
      witnessOrdinaryAnalyticNativeCoefficient h₀ h₁ hA hdet D hD 5 := by
  let a := witnessOrdinaryAnalyticNativeCoefficient h₀ h₁ hA hdet D hD 5
  let b := ((K₀ h₀ h₁ hA hdet D hD).extendXIso E (show E.f (5 : ℕ) = (5 : ℤ) by decide)).inv
  let c := (additiveHolomorphicDirectExtension h₀ h₁ hA hdet D hD).hom.f 5
  let d := witnessOrdinaryAnalyticDegreeRead h₀ h₁ hA hdet D hD 5
  let x := (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso (Y h₀ h₁ hA hdet D hD) 5).hom
  let y := (ordinaryCompactHolomorphicAdditive h₀ h₁ hA hdet D hD).f 5
  have h : b ≫ c ≫ d = 𝟙 _ := ordinaryAnalyticDegreeRead_comp h₀ h₁ hA hdet D hD 5
  change (x ≫ y ≫ b) ≫ c ≫ d = a
  simp only [Category.assoc,h,Category.comp_id]
  rfl

theorem witnessOrdinaryAnalyticPreviousCoefficient_read :
    witnessOrdinaryAnalyticPreviousCoefficient h₀ h₁ hA hdet D hD ≫
      witnessOrdinaryAnalyticDegreeRead h₀ h₁ hA hdet D hD 4 =
      witnessOrdinaryAnalyticNativeCoefficient h₀ h₁ hA hdet D hD 4 := by
  let a := witnessOrdinaryAnalyticNativeCoefficient h₀ h₁ hA hdet D hD 4
  let b := ((K₀ h₀ h₁ hA hdet D hD).extendXIso E (show E.f (4 : ℕ) = (4 : ℤ) by decide)).inv
  let c := (additiveHolomorphicDirectExtension h₀ h₁ hA hdet D hD).hom.f 4
  let d := witnessOrdinaryAnalyticDegreeRead h₀ h₁ hA hdet D hD 4
  let x := (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso (Y h₀ h₁ hA hdet D hD) 4).hom
  let y := (ordinaryCompactHolomorphicAdditive h₀ h₁ hA hdet D hD).f 4
  have h : b ≫ c ≫ d = 𝟙 _ := ordinaryAnalyticDegreeRead_comp h₀ h₁ hA hdet D hD 4
  change (x ≫ y ≫ b) ≫ c ≫ d = a
  simp only [Category.assoc,h,Category.comp_id]
  rfl

private theorem analyticTopDegreeRead_comp :
    ((K₀ h₀ h₁ hA hdet D hD).extendXIso E (show E.f (5 : ℕ) = (5 : ℤ) by decide)).inv ≫
      (additiveHolomorphicDirectExtension h₀ h₁ hA hdet D hD).hom.f 5 ≫
      witnessAnalyticTopDegreeRead h₀ h₁ hA hdet D hD = 𝟙 _ := by
  let P := pa (f h₀ h₁ hA hdet D hD)
  let U₀ := complexSheafUnderlying (T h₀ h₁ hA hdet D hD)
  let H₀ := H h₀ h₁ hA hdet D hD
  let : P.Additive := ⟨by intros; rfl⟩
  let : U₀.Additive := complexSheafUnderlying_additive _
  let : P.PreservesZeroMorphisms := regularAdditivePushforwardZero (f h₀ h₁ hA hdet D hD)
  let : U₀.PreservesZeroMorphisms := regularForgetZero (T h₀ h₁ hA hdet D hD)
  let H₁ := (U₀.mapHomologicalComplex (.up ℕ)).obj H₀
  let a := Complex.Extension.mapExtendIso P E H₁
  let b := Complex.Extension.mapExtendIso U₀ E H₀
  let h : E.f (5 : ℕ) = (5 : ℤ) := by decide
  let eK := (K₀ h₀ h₁ hA hdet D hD).extendXIso E h
  let eU := H₁.extendXIso E h
  let eH := H₀.extendXIso E h
  have ha : a.hom.f 5 ≫ eK.hom = P.map eU.hom :=
    ResolutionMapExtension.Complex.mapExtendIso_hom_f P E H₁ h
  have hb : b.hom.f 5 ≫ eU.hom = U₀.map eH.hom :=
    ResolutionMapExtension.Complex.mapExtendIso_hom_f U₀ E H₀ h
  have ha' : a.inv.f 5 ≫ a.hom.f 5 = 𝟙 _ :=
    congrArg (fun (m : (K₀ h₀ h₁ hA hdet D hD).extend E ⟶
      (K₀ h₀ h₁ hA hdet D hD).extend E) => m.f 5) a.inv_hom_id
  have hb' : b.inv.f 5 ≫ b.hom.f 5 = 𝟙 _ :=
    congrArg (fun (m : H₁.extend E ⟶ H₁.extend E) => m.f 5) b.inv_hom_id
  have haInv : a.inv.f 5 ≫ P.map eU.hom = eK.hom := by
    rw [← ha,← Category.assoc,ha',Category.id_comp]
  have hbInv : b.inv.f 5 ≫ U₀.map eH.hom = eU.hom := by
    rw [← hb,← Category.assoc,hb',Category.id_comp]
  change eK.inv ≫ (a.inv.f 5 ≫ P.map (b.inv.f 5)) ≫ P.map (U₀.map eH.hom) = _
  simp only [Category.assoc]
  rw [← P.map_comp,hbInv,haInv,eK.inv_hom_id]

private theorem holomorphicDirectTransport_top {Z Y : TopCat.{0}} {p r : Z ⟶ Y}
    (h : p = r) (K : CochainComplex (TopCat.Sheaf C Z) ℕ) (n : ℕ)
    (s₀ : ((complexSheafUnderlying Z).obj (K.X n)).obj.obj (op ⊤)) :
    ((complexSheafUnderlying Y).map
      ((eqToHom (congrArg (fun u => (pcNat u).obj K) h)).f n)).hom.app (op ⊤) s₀ = s₀ := by
  subst r
  simp

/-- The index and direct-image identifications preserve the actual top
section of the common analytic complement. -/
theorem witnessOpenAnalyticTopToCompact_top
    (s₀ : ((H₁ h₀ h₁ hA hdet D hD).X 5).obj.obj (op ⊤)) :
    (witnessAnalyticTopDegreeRead h₀ h₁ hA hdet D hD).hom.app (op ⊤)
      ((witnessOpenAnalyticTopToCompact h₀ h₁ hA hdet D hD).hom.app (op ⊤) s₀) = s₀ := by
  have hm : witnessOpenAnalyticTopToCompact h₀ h₁ hA hdet D hD ≫
      witnessAnalyticTopDegreeRead h₀ h₁ hA hdet D hD =
      analyticExteriorPushforwardFactor h₀ h₁ hA hdet D hD 5 := by
    unfold witnessOpenAnalyticTopToCompact
    rw [Category.assoc,Category.assoc,analyticTopDegreeRead_comp,Category.comp_id]
  have h := congrArg (fun w => w.hom.app (op ⊤) s₀) hm
  exact h.trans (holomorphicDirectTransport_top (factorMap h₀ h₁ hA hdet D hD)
    (H h₀ h₁ hA hdet D hD) 5 s₀)

theorem witnessOrdinaryAnalyticTopCoefficient_eq_open :
    witnessOrdinaryAnalyticTopCoefficient h₀ h₁ hA hdet D hD =
      (SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf).map
          (exteriorModuleSheafToPushforward (i h₀ h₁ hA hdet D hD) 5) ≫
        (pa (j h₀ h₁ hA hdet D hD)).map (witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD 5) ≫
        witnessOpenAnalyticTopToCompact h₀ h₁ hA hdet D hD := by
  unfold witnessOrdinaryAnalyticTopCoefficient ordinaryExteriorMappedTerm witnessOpenAnalyticTopToCompact
  simp only [Category.assoc,reassoc_of% (ordinaryCompactHolomorphicAdditive_app h₀ h₁ hA hdet D hD 5)]

def witnessOpenAnalyticPreviousToCompact :
    (pa (j h₀ h₁ hA hdet D hD)).obj ((Qo h₀ h₁ hA hdet D hD).X 4) ⟶
      ((paInt (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj).X 4 :=
  analyticExteriorPushforwardFactor h₀ h₁ hA hdet D hD 4 ≫
    ((K₀ h₀ h₁ hA hdet D hD).extendXIso E (show E.f (4 : ℕ) = (4 : ℤ) by decide)).inv ≫
    (additiveHolomorphicDirectExtension h₀ h₁ hA hdet D hD).hom.f 4

theorem witnessOrdinaryAnalyticPreviousCoefficient_eq_open :
    witnessOrdinaryAnalyticPreviousCoefficient h₀ h₁ hA hdet D hD =
      (SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf).map
          (exteriorModuleSheafToPushforward (i h₀ h₁ hA hdet D hD) 4) ≫
        (pa (j h₀ h₁ hA hdet D hD)).map (witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD 4) ≫
        witnessOpenAnalyticPreviousToCompact h₀ h₁ hA hdet D hD := by
  unfold witnessOrdinaryAnalyticPreviousCoefficient ordinaryExteriorMappedTerm witnessOpenAnalyticPreviousToCompact
  simp only [Category.assoc,reassoc_of% (ordinaryCompactHolomorphicAdditive_app h₀ h₁ hA hdet D hD 4)]

#print axioms witnessOrdinaryTwoTermToAnalyticCommonOpen
#print axioms witnessOrdinaryTwoTermToAnalyticCommonOpen_previousTerm
#print axioms witnessOrdinaryAnalyticPreviousCoefficient_eq_open
#print axioms witnessOrdinaryAnalyticTopCoefficient_read
#print axioms witnessOrdinaryAnalyticPreviousCoefficient_read
#print axioms witnessOpenAnalyticExteriorMap_top
#print axioms witnessOpenAnalyticExteriorMap_factor
#print axioms witnessOpenAnalyticExteriorMap_section
#print axioms witnessOrdinaryTwoTermToAnalyticCommonOpen_lastTerm
#print axioms witnessOrdinaryAnalyticTopCoefficient_eq_open
#print axioms witnessOpenAnalyticTopToCompact_top

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
