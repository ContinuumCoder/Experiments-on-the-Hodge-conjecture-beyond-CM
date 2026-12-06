import MumfordUpstream.CubicWitnessCommonToFullCoefficients
import MumfordUpstream.CubicWitnessRegularAnalyticToCommon
import MumfordUpstream.CubicWitnessRegularComplementExteriorTransport
import MumfordUpstream.OrdinaryAnalyticCoefficientStructureChange
import MumfordUpstream.CubicWitnessRegularLogAnalyticCoefficientNormalization

/-! The ordinary analytic coefficient through the common complement
equals direct restriction to the full original regular complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.TopologicalCochainPushforward
open MumfordUpstream.NativeHolomorphicSheafPullback MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5300000
set_option maxRecDepth 15000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev V := witnessOriginalComplementOver
private abbrev Y := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev W := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev a := Analytification.Base.analytificationMap V
private abbrev b := witnessOriginalFullToCommonTopHom h₀ h₁ hA hdet D hD
private abbrev c := witnessCommonOpenAnalyticToZariski h₀ h₁ hA hdet D hD
private abbrev j := witnessModificationComplementInclusion h₀ h₁ hA hdet D hD
private abbrev e := inv (witnessModificationComplementProjection h₀ h₁ hA hdet D hD)
private abbrev i := witnessRegularComplementIntoModification h₀ h₁ hA hdet D hD
private abbrev s := witnessCommonComplementToZariski h₀ h₁ hA hdet D hD
private abbrev t := witnessOriginalFullToCompactZariski h₀ h₁ hA hdet D hD
private abbrev g {X Y : Over complexBase} (f : X ⟶ Y) := f.left.base
private abbrev P {T U : TopCat.{0}} (f : T ⟶ U) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f
private abbrev F (Z : Scheme.{0}) := SheafOfModules.toSheaf Z.ringCatSheaf
private abbrev T := TopCat.of (schemeComplexPoints V)
private abbrev H (q : ℕ) := (complexSheafUnderlying T).obj
  ((Holomorphic.SheafComplex.sheafComplex (RegularSmoothness.NativeModel V) T).X q)

theorem witnessOriginalFullToCompactZariski_eq_direct :
    a ≫ g (i h₀ h₁ hA hdet D hD) = t h₀ h₁ hA hdet D hD := by
  let j₀ := witnessOriginalComplementInRegular
  let k₀ := witnessRegularAmbientToModification h₀ h₁ hA hdet D hD
  change a ≫ (g j₀ ≫ g k₀) = schemeComplexPointsFunctor.map j₀ ≫
    Analytification.Base.analytificationMap witnessRegularAmbientOver ≫ g k₀
  have h : schemeComplexPointsFunctor.map j₀ ≫
      Analytification.Base.analytificationMap witnessRegularAmbientOver = a ≫ g j₀ :=
    Analytification.Base.analytificationMap_naturality j₀
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g k₀) h.symm).trans (Category.assoc _ _ _))

private theorem pathAlongProjection :
    b h₀ h₁ hA hdet D hD ≫ c h₀ h₁ hA hdet D hD =
      a ≫ g (e h₀ h₁ hA hdet D hD) :=
  Analytification.Base.analytificationMap_naturality (e h₀ h₁ hA hdet D hD)

theorem witnessNativeOriginalFullToCompact :
    a ≫ g (e h₀ h₁ hA hdet D hD ≫ j h₀ h₁ hA hdet D hD) =
      t h₀ h₁ hA hdet D hD :=
  (congrArg (fun f : V.left ⟶ (Y h₀ h₁ hA hdet D hD).left => a ≫ f.base)
    (witnessRegularComplementIntoModification_native h₀ h₁ hA hdet D hD).symm).trans
      (witnessOriginalFullToCompactZariski_eq_direct h₀ h₁ hA hdet D hD)

theorem witnessOrdinaryNativeCoefficient_toFullOriginal (q : ℕ) :
    witnessOrdinaryAnalyticNativeCoefficient h₀ h₁ hA hdet D hD q ≫
      witnessCommonOriginalDegreePullback h₀ h₁ hA hdet D hD q ≫
      witnessCommonOriginalDegreeTransport h₀ h₁ hA hdet D hD q =
    ordinaryAnalyticDirectCoefficient (e h₀ h₁ hA hdet D hD ≫ j h₀ h₁ hA hdet D hD) q ≫
      (eqToIso (congrArg (fun f => P f)
        (witnessNativeOriginalFullToCompact h₀ h₁ hA hdet D hD))).hom.app (H q) := by
  unfold witnessCommonOriginalDegreePullback witnessCommonOriginalDegreeTransport
  let f := b h₀ h₁ hA hdet D hD
  let k := c h₀ h₁ hA hdet D hD
  let J := j h₀ h₁ hA hdet D hD
  let E := e h₀ h₁ hA hdet D hD
  let O := s h₀ h₁ hA hdet D hD
  let Z := t h₀ h₁ hA hdet D hD
  let u := witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD q
  let L := (complexSheafUnderlying (TopCat.of (↥(Open.AffineIsoEvaluation.analyticOpen
    (W h₀ h₁ hA hdet D hD) ⊤)))).obj
    ((Holomorphic.SheafComplex.sheafComplex (RegularSmoothness.NativeModel (W h₀ h₁ hA hdet D hD))
      (TopCat.of (↥(Open.AffineIsoEvaluation.analyticOpen (W h₀ h₁ hA hdet D hD) ⊤)))).X q)
  let v : L ⟶ (P f).obj (H q) := witnessCommonToOriginalFullCoefficient h₀ h₁ hA hdet D hD q
  let C := (F (Y h₀ h₁ hA hdet D hD).left).map (exteriorModuleSheafToPushforward J q)
  let h₁' := witnessCommonOpenAnalyticToZariski_factors h₀ h₁ hA hdet D hD
  let h₂' := witnessOriginalFullToCompactZariski_factors_common h₀ h₁ hA hdet D hD
  let h₃' := pathAlongProjection h₀ h₁ hA hdet D hD
  let h₄' := witnessNativeOriginalFullToCompact h₀ h₁ hA hdet D hD
  let χ := additivePushforwardComposition f k
  let σ := eqToIso (congrArg (fun z => P z) h₃')
  let m := u ≫ (P k).map v ≫ χ.hom.app (H q)
  have hm : m ≫ σ.hom.app (H q) = ordinaryAnalyticDirectCoefficient E q := by
    change (u ≫ (P k).map v ≫ χ.hom.app (H q)) ≫ σ.hom.app (H q) = _
    simp only [Category.assoc]
    exact witnessOpenAnalyticExteriorMap_toOriginal_direct h₀ h₁ hA hdet D hD q
  have hc := additivePushforwardComposition_readout_reindex f k (g J) h₁' h₂' (K := H q) u v
  let τ := additivePushforwardComposition (f ≫ k) (g J) ≪≫ eqToIso (congrArg (fun z => P z)
    ((Category.assoc f k (g J)).trans ((congrArg (f ≫ ·) h₁').trans h₂')))
  rw [witnessOrdinaryAnalyticNativeCoefficient_eq_open]
  simp only [Category.assoc]
  rw [witnessAnalyticExteriorPushforwardFactor_eq]
  change C ≫ ((P (g J)).map u ≫
      (additivePushforwardComposition k (g J) ≪≫ eqToIso (congrArg (fun z => P z) h₁')).hom.app _ ≫
        (P O).map v ≫ _) =
    ordinaryAnalyticDirectCoefficient (E ≫ J) q ≫ _
  rw [hc]
  let τ' := additivePushforwardComposition (a ≫ g E) (g J) ≪≫ eqToIso (congrArg (fun z => P z) h₄')
  have hτ : (P (g J)).map (σ.hom.app (H q)) ≫ τ'.hom.app (H q) = τ.hom.app (H q) :=
    additivePushforwardComposition_transport_outer h₃' (g J) h₄' (H q)
  change C ≫ (P (g J)).map m ≫ τ.hom.app (H q) =
    ordinaryAnalyticDirectCoefficient (E ≫ J) q ≫ (eqToIso (congrArg (fun f => P f) h₄')).hom.app (H q)
  rw [← hτ,← (P (g J)).map_comp_assoc,hm]
  change C ≫ (P (g J)).map (ordinaryAnalyticDirectCoefficient E q) ≫
    (additivePushforwardComposition (a ≫ g E) (g J)).hom.app (H q) ≫ _ = _
  let r := (eqToIso (congrArg (fun f => P f) h₄')).hom.app (H q)
  symm
  trans (C ≫ (P (g J)).map (ordinaryAnalyticDirectCoefficient E q) ≫
    (additivePushforwardComposition (a ≫ g E) (g J)).hom.app (H q)) ≫ r
  · exact congrArg (· ≫ r) (ordinaryAnalyticDirectCoefficient_comp E J q).symm
  · simp only [Category.assoc]
    rfl

#print axioms witnessOriginalFullToCompactZariski_eq_direct
#print axioms witnessOrdinaryNativeCoefficient_toFullOriginal

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

