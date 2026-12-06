import MumfordUpstream.CubicWitnessOriginalFullExteriorNaturality
import MumfordUpstream.AdditivePushforwardCompositionCoherence
import MumfordUpstream.OrdinaryAnalyticDirectCoefficient

/-! The native ordinary coefficient on the common top open has the
same readout as its pullback directly to the full original complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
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
set_option maxHeartbeats 5200000
set_option maxRecDepth 15000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev W := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev V := witnessOriginalComplementOver
private abbrev F (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  RegularSmoothness.NativeModel Z
private abbrev Φ := Open.AffineIsoEvaluation.analyticOpen (W h₀ h₁ hA hdet D hD) ⊤
private abbrev T := TopCat.of (↥(Φ h₀ h₁ hA hdet D hD))
private abbrev A (Z : Over complexBase) := TopCat.of (schemeComplexPoints Z)
private abbrev s := (Subtype.val : Φ h₀ h₁ hA hdet D hD → schemeComplexPoints (W h₀ h₁ hA hdet D hD))
private theorem hs :
    ContMDiff 𝓘(ℂ,F (W h₀ h₁ hA hdet D hD)) 𝓘(ℂ,F (W h₀ h₁ hA hdet D hD)) ∞ (s h₀ h₁ hA hdet D hD) :=
  contMDiff_subtype_val
private abbrev g := holomorphicTopHom (s h₀ h₁ hA hdet D hD) (hs h₀ h₁ hA hdet D hD)
private abbrev a := Analytification.Base.analytificationMap (W h₀ h₁ hA hdet D hD)
private abbrev k := g h₀ h₁ hA hdet D hD ≫ a h₀ h₁ hA hdet D hD
private abbrev z := witnessOriginalFullToCommonTop h₀ h₁ hA hdet D hD
private abbrev hz := witnessOriginalFullToCommonTop_holomorphic h₀ h₁ hA hdet D hD
private abbrev b := holomorphicTopHom (z h₀ h₁ hA hdet D hD) (hz h₀ h₁ hA hdet D hD)
private abbrev e := inv (witnessModificationComplementProjection h₀ h₁ hA hdet D hD)
private abbrev m := schemeComplexPoints.map (e h₀ h₁ hA hdet D hD)
private abbrev hm := OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps.contMDiff_nativeScheme_map
  (e h₀ h₁ hA hdet D hD) ∞
private abbrev d := holomorphicTopHom (m h₀ h₁ hA hdet D hD) (hm h₀ h₁ hA hdet D hD)
private abbrev H (q : ℕ) :=
  (complexSheafUnderlying (A V)).obj ((Holomorphic.SheafComplex.sheafComplex (F V) (A V)).X q)
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f
private abbrev u (q : ℕ) := (complexSheafUnderlying (T h₀ h₁ hA hdet D hD)).map
  ((holomorphicSheafDirectPullback (z h₀ h₁ hA hdet D hD) (hz h₀ h₁ hA hdet D hD)).f q)
private abbrev v (q : ℕ) := (complexSheafUnderlying (A (W h₀ h₁ hA hdet D hD))).map
  ((holomorphicSheafDirectPullback (s h₀ h₁ hA hdet D hD) (hs h₀ h₁ hA hdet D hD)).f q)
private abbrev w (q : ℕ) := (complexSheafUnderlying (A (W h₀ h₁ hA hdet D hD))).map
  ((holomorphicSheafDirectPullback (m h₀ h₁ hA hdet D hD) (hm h₀ h₁ hA hdet D hD)).f q)

theorem witnessOpenAnalyticExteriorMap_toFull (q : ℕ) :
    witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD q ≫
      (P (k h₀ h₁ hA hdet D hD)).map (u h₀ h₁ hA hdet D hD q) ≫
      (additivePushforwardComposition (b h₀ h₁ hA hdet D hD) (k h₀ h₁ hA hdet D hD)).hom.app (H q) =
    witnessFullComplementAnalyticExteriorMap h₀ h₁ hA hdet D hD q ≫
      (P (a h₀ h₁ hA hdet D hD)).map (w h₀ h₁ hA hdet D hD q) ≫
      (additivePushforwardComposition (d h₀ h₁ hA hdet D hD) (a h₀ h₁ hA hdet D hD)).hom.app (H q) := by
  let f := b h₀ h₁ hA hdet D hD
  let g₀ := g h₀ h₁ hA hdet D hD
  let a₀ := a h₀ h₁ hA hdet D hD
  let c := v h₀ h₁ hA hdet D hD q
  let l := u h₀ h₁ hA hdet D hD q
  let e₀ := additivePushforwardComposition g₀ a₀
  let K₀ := H q
  let M := (complexSheafUnderlying (T h₀ h₁ hA hdet D hD)).obj
    ((Holomorphic.SheafComplex.sheafComplex (F (W h₀ h₁ hA hdet D hD)) (T h₀ h₁ hA hdet D hD)).X q)
  let j := witnessFullComplementAnalyticExteriorMap h₀ h₁ hA hdet D hD q
  have hw : w h₀ h₁ hA hdet D hD q = c ≫ (P g₀).map l := by
    have h := congrArg (complexSheafUnderlying (A (W h₀ h₁ hA hdet D hD))).map
      (witnessOriginalFullHolomorphicPullback_factor h₀ h₁ hA hdet D hD q)
    rw [Functor.map_comp] at h
    exact h
  rw [witnessOpenAnalyticExteriorMap_factor,hw,(P a₀).map_comp]
  simp only [Category.assoc]
  change j ≫ (P a₀).map c ≫ e₀.hom.app M ≫ (P (g₀ ≫ a₀)).map l ≫
    (additivePushforwardComposition f (g₀ ≫ a₀)).hom.app K₀ =
    j ≫ (P a₀).map c ≫ (P a₀).map ((P g₀).map l) ≫
      (additivePushforwardComposition (d h₀ h₁ hA hdet D hD) a₀).hom.app K₀
  have hh := e₀.hom.naturality l
  change (P a₀).map ((P g₀).map l) ≫ e₀.hom.app ((P f).obj K₀) =
    e₀.hom.app M ≫ (P (g₀ ≫ a₀)).map l at hh
  rw [← Category.assoc (e₀.hom.app M),← hh]
  simp only [Category.assoc]
  rw [← additivePushforwardComposition_hom_assoc f g₀ a₀ K₀]
  try rfl

private abbrev S (Z : Over complexBase) := SheafOfModules.toSheaf Z.left.ringCatSheaf
private abbrev originalA := Analytification.Base.analytificationMap V
private abbrev originalUnit (q : ℕ) :=
  (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso V q).hom ≫
    (complexSheafUnderlying V.left.toTopCat).map
      ((Algebraic.HolomorphicSheafMap.algebraicToHolomorphicSheafMap V).f q)

private def toOriginalAnalyticSquare (q : ℕ) :
    (P (b h₀ h₁ hA hdet D hD ≫ k h₀ h₁ hA hdet D hD)).obj (H q) ≅
      (P (e h₀ h₁ hA hdet D hD).left.base).obj ((P originalA).obj (H q)) :=
  (additivePushforwardComposition (d h₀ h₁ hA hdet D hD) (a h₀ h₁ hA hdet D hD)).symm.app (H q) ≪≫
    (additiveAnalytificationPushforwardSquare (e h₀ h₁ hA hdet D hD)).app (H q)

theorem witnessOpenAnalyticExteriorMap_toOriginal (q : ℕ) :
    witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD q ≫
      (P (k h₀ h₁ hA hdet D hD)).map (u h₀ h₁ hA hdet D hD q) ≫
      (additivePushforwardComposition (b h₀ h₁ hA hdet D hD) (k h₀ h₁ hA hdet D hD)).hom.app (H q) ≫
      (toOriginalAnalyticSquare h₀ h₁ hA hdet D hD q).hom =
    (S (W h₀ h₁ hA hdet D hD)).map
      (AlgebraicExteriorModuleSheaf.exteriorModuleSheafToPushforward (e h₀ h₁ hA hdet D hD) q) ≫
      (P (e h₀ h₁ hA hdet D hD).left.base).map (originalUnit q) := by
  let r := witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD q
  let u₀ := (P (k h₀ h₁ hA hdet D hD)).map (u h₀ h₁ hA hdet D hD q)
  let t := (additivePushforwardComposition (b h₀ h₁ hA hdet D hD) (k h₀ h₁ hA hdet D hD)).hom.app (H q)
  let v := (toOriginalAnalyticSquare h₀ h₁ hA hdet D hD q).hom
  have h := congrArg (· ≫ v) (witnessOpenAnalyticExteriorMap_toFull h₀ h₁ hA hdet D hD q)
  change r ≫ u₀ ≫ t ≫ v = _
  rw [← Category.assoc u₀ t v,← Category.assoc r (u₀ ≫ t) v]
  refine h.trans ?_
  let t' := (additivePushforwardComposition (d h₀ h₁ hA hdet D hD) (a h₀ h₁ hA hdet D hD)).app (H q)
  let u' := (P (a h₀ h₁ hA hdet D hD)).map (w h₀ h₁ hA hdet D hD q)
  let r' := witnessFullComplementAnalyticExteriorMap h₀ h₁ hA hdet D hD q
  let s' := (additiveAnalytificationPushforwardSquare (e h₀ h₁ hA hdet D hD)).hom.app (H q)
  change (r' ≫ u' ≫ t'.hom) ≫ t'.inv ≫ s' = _
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  exact witnessOriginalFullExteriorNaturality h₀ h₁ hA hdet D hD q

theorem witnessOpenAnalyticExteriorMap_toOriginal_direct (q : ℕ) :
    witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD q ≫
      (P (k h₀ h₁ hA hdet D hD)).map (u h₀ h₁ hA hdet D hD q) ≫
      (additivePushforwardComposition (b h₀ h₁ hA hdet D hD) (k h₀ h₁ hA hdet D hD) ≪≫
        eqToIso (congrArg (fun f => P f)
          (Analytification.Base.analytificationMap_naturality (e h₀ h₁ hA hdet D hD)))).hom.app (H q) =
    AlgebraicExteriorModuleSheaf.ordinaryAnalyticDirectCoefficient (e h₀ h₁ hA hdet D hD) q := by
  let q' := e h₀ h₁ hA hdet D hD
  let t := toOriginalAnalyticSquare h₀ h₁ hA hdet D hD q
  let g := q'.left.base
  let h := (eqToIso (congrArg (fun z => P z)
    (Analytification.Base.analytificationMap_naturality q'))).hom.app (H q)
  let σ := (additivePushforwardComposition originalA g).app (H q)
  let c := (additivePushforwardComposition (d h₀ h₁ hA hdet D hD)
    (a h₀ h₁ hA hdet D hD)).app (H q)
  have ht : t.hom ≫ σ.hom = h := by
    change (c.inv ≫ c.hom ≫ h ≫ σ.inv) ≫ σ.hom = h
    simp only [Category.assoc,Iso.inv_hom_id_assoc,σ.inv_hom_id]
    exact Category.comp_id h
  let f := witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD q
  let v := (P (k h₀ h₁ hA hdet D hD)).map (u h₀ h₁ hA hdet D hD q)
  let τ := (additivePushforwardComposition (b h₀ h₁ hA hdet D hD)
    (k h₀ h₁ hA hdet D hD)).hom.app (H q)
  let A₀ := (S (W h₀ h₁ hA hdet D hD)).map (AlgebraicExteriorModuleSheaf.exteriorModuleSheafToPushforward q' q)
  change f ≫ v ≫ τ ≫ h = _
  rw [← ht]
  have hv := congrArg (· ≫ σ.hom) (witnessOpenAnalyticExteriorMap_toOriginal h₀ h₁ hA hdet D hD q)
  simp only [Category.assoc] at hv
  have hu : AlgebraicExteriorModuleSheaf.ordinaryAnalyticExteriorUnit V q = originalUnit q :=
    ordinaryAnalyticFormUnit_forget V q
  refine hv.trans ?_
  exact (congrArg (fun z => A₀ ≫ (P g).map z ≫ σ.hom) hu.symm).trans
    (AlgebraicExteriorModuleSheaf.ordinaryAnalyticDirectCoefficient_from_unit q' q)

#print axioms witnessOpenAnalyticExteriorMap_toFull
#print axioms witnessOpenAnalyticExteriorMap_toOriginal
#print axioms witnessOpenAnalyticExteriorMap_toOriginal_direct

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
