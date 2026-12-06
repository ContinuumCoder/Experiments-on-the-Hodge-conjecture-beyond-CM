import MumfordUpstream.CubicWitnessRegularAnalyticSquare
import MumfordUpstream.AdditiveHolomorphicCochainPullback
import MumfordUpstream.CubicWitnessStrictCommonHypercohomology

/-! Ordinary cochains on the analytic complement of the original regular
pair pull back to the actual common complement by its scheme projection. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.NativeHolomorphicExteriorPullback MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.TopologicalCochainPushforward
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Manifold ContDiff

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4600000
set_option maxRecDepth 10000

private abbrev A := AddCommGrpCat.{0}
private abbrev Sh (T : TopCat.{0}) := T.Sheaf A
private abbrev P {T Y : TopCat.{0}} (f : T ⟶ Y) := TopCat.Sheaf.pushforward A f

local instance nativeAdditiveDirectZero {T Y : TopCat.{0}} (f : T ⟶ Y) :
    (P f).PreservesZeroMorphisms := ⟨by intros; rfl⟩

private abbrev Pp {T Y : TopCat.{0}} (f : T ⟶ Y) :=
  letI : (P f).PreservesZeroMorphisms := nativeAdditiveDirectZero f
  (P f).mapCochainComplexPlus

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev V := witnessOriginalComplementOver
private abbrev W (Z : Over complexBase) := Open.AffineIsoEvaluation.analyticOpen Z ⊤
private abbrev T (Z : Over complexBase) := TopCat.of (↥(W Z))
private abbrev g := witnessCommonOpenToOriginalTop h₀ h₁ hA hdet D hD
private abbrev g' := witnessOriginalTopToCommonOpen h₀ h₁ hA hdet D hD
private abbrev f₀ := witnessOriginalTopToCompactZariski h₀ h₁ hA hdet D hD
private abbrev f := witnessCommonComplementToZariski h₀ h₁ hA hdet D hD
private abbrev π := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  RegularSmoothness.NativeModel Z
private abbrev L (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  additiveHolomorphicPlus (T Z) (E Z)
private abbrev R := (witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).X₂

def witnessCommonOpenHolomorphicPullback :
    L V ⟶ (Pp (g h₀ h₁ hA hdet D hD)).obj (L (U h₀ h₁ hA hdet D hD)) :=
  additiveHolomorphicDirectPullback
    (analyticOpenRestriction (π h₀ h₁ hA hdet D hD) (W V))
    (analyticOpenRestriction_contMDiff (π h₀ h₁ hA hdet D hD) (W V))

def witnessOriginalTopHolomorphicPullback :
    L (U h₀ h₁ hA hdet D hD) ⟶ (Pp (g' h₀ h₁ hA hdet D hD)).obj (L V) :=
  additiveHolomorphicDirectPullback
    (analyticOpenRestriction (inv (π h₀ h₁ hA hdet D hD)) (W (U h₀ h₁ hA hdet D hD)))
    (analyticOpenRestriction_contMDiff (inv (π h₀ h₁ hA hdet D hD)) (W (U h₀ h₁ hA hdet D hD)))

private def compositionIso {T₁ T₂ Z : TopCat.{0}}
    {a : T₁ ⟶ T₂} {b : T₂ ⟶ Z} {p : T₁ ⟶ Z} (h : a ≫ b = p)
    (K : CochainComplex.Plus (Sh T₁)) :
    (Pp b).obj ((Pp a).obj K) ≅ (Pp p).obj K := by
  letI : (P a).PreservesZeroMorphisms := nativeAdditiveDirectZero a
  letI : (P b).PreservesZeroMorphisms := nativeAdditiveDirectZero b
  letI : (P p).PreservesZeroMorphisms := nativeAdditiveDirectZero p
  let e := additivePushforwardComposition a b ≪≫ eqToIso (congrArg (fun m => P m) h)
  exact (mapCochainComplexPlusCompNatIso (P a) (P b) e).app K

private def commonCompositionIso (K : CochainComplex.Plus (Sh (T (U h₀ h₁ hA hdet D hD)))) :
    (Pp (f₀ h₀ h₁ hA hdet D hD)).obj ((Pp (g h₀ h₁ hA hdet D hD)).obj K) ≅
      (Pp (f h₀ h₁ hA hdet D hD)).obj K :=
  compositionIso (witnessCommonComplementToZariski_factors_regular h₀ h₁ hA hdet D hD) K

private def originalCompositionIso (K : CochainComplex.Plus (Sh (T V))) :
    (Pp (f h₀ h₁ hA hdet D hD)).obj ((Pp (g' h₀ h₁ hA hdet D hD)).obj K) ≅
      (Pp (f₀ h₀ h₁ hA hdet D hD)).obj K :=
  compositionIso (witnessOriginalTopToCompactZariski_factors_common h₀ h₁ hA hdet D hD) K

/-- Pullback of the original regular-pair realization, on the same compact
logarithmic source and along the actual common-open map. -/
def witnessOriginalRegularCochainToCommon
    (c : R h₀ h₁ hA hdet D hD hForm ⟶ (Pp (f₀ h₀ h₁ hA hdet D hD)).obj (L V)) :
    R h₀ h₁ hA hdet D hD hForm ⟶
      (Pp (f h₀ h₁ hA hdet D hD)).obj (L (U h₀ h₁ hA hdet D hD)) :=
  c ≫ (Pp (f₀ h₀ h₁ hA hdet D hD)).map (witnessCommonOpenHolomorphicPullback h₀ h₁ hA hdet D hD) ≫
    (commonCompositionIso h₀ h₁ hA hdet D hD (L (U h₀ h₁ hA hdet D hD))).hom

def witnessCommonCochainToOriginalRegular
    (c : R h₀ h₁ hA hdet D hD hForm ⟶
      (Pp (f h₀ h₁ hA hdet D hD)).obj (L (U h₀ h₁ hA hdet D hD))) :
    R h₀ h₁ hA hdet D hD hForm ⟶ (Pp (f₀ h₀ h₁ hA hdet D hD)).obj (L V) :=
  c ≫ (Pp (f h₀ h₁ hA hdet D hD)).map (witnessOriginalTopHolomorphicPullback h₀ h₁ hA hdet D hD) ≫
    (originalCompositionIso h₀ h₁ hA hdet D hD (L V)).hom

private abbrev V₀ := TopCat.of (schemeComplexPoints V)
private abbrev g₁ := witnessOriginalFullToCommonTopHom h₀ h₁ hA hdet D hD
private abbrev f₁ := witnessOriginalFullToCompactZariski h₀ h₁ hA hdet D hD
private abbrev L₀ := additiveHolomorphicPlus V₀ (E V)

def witnessOriginalFullHolomorphicPullback :
    L (U h₀ h₁ hA hdet D hD) ⟶ (Pp (g₁ h₀ h₁ hA hdet D hD)).obj L₀ :=
  additiveHolomorphicDirectPullback (witnessOriginalFullToCommonTop h₀ h₁ hA hdet D hD)
    (witnessOriginalFullToCommonTop_holomorphic h₀ h₁ hA hdet D hD)

/-- The same strict lift, realized in the native holomorphic complex
on the entire original regular complement. -/
def witnessStrictOrdinaryOriginalFull :
    R h₀ h₁ hA hdet D hD hForm ⟶ (Pp (f₁ h₀ h₁ hA hdet D hD)).obj L₀ :=
  witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm ≫
    witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm ≫
    (Pp (f h₀ h₁ hA hdet D hD)).map (witnessOriginalFullHolomorphicPullback h₀ h₁ hA hdet D hD) ≫
      (compositionIso (witnessOriginalFullToCompactZariski_factors_common h₀ h₁ hA hdet D hD) L₀).hom

def witnessOrdinaryCommonToOriginalFull :
    (Pp (f h₀ h₁ hA hdet D hD)).obj (L (U h₀ h₁ hA hdet D hD)) ⟶
      (Pp (f₁ h₀ h₁ hA hdet D hD)).obj L₀ :=
  (Pp (f h₀ h₁ hA hdet D hD)).map (witnessOriginalFullHolomorphicPullback h₀ h₁ hA hdet D hD) ≫
    (compositionIso (witnessOriginalFullToCompactZariski_factors_common h₀ h₁ hA hdet D hD) L₀).hom

theorem witnessStrictOrdinaryOriginalFull_comp_regular :
    (witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm).hom ≫
      (witnessStrictOrdinaryOriginalFull h₀ h₁ hA hdet D hD hForm).hom =
    witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD ≫
      (witnessOrdinaryCommonToOriginalFull h₀ h₁ hA hdet D hD).hom := by
  let r := (witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm).hom
  let t := (witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm).hom
  let b := (witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm).hom
  let g := (witnessOrdinaryCommonToOriginalFull h₀ h₁ hA hdet D hD).hom
  have h : (r ≫ t) ≫ b = witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD :=
    witnessRelaxedAnalyticCochain_regular h₀ h₁ hA hdet D hD hForm
  change r ≫ t ≫ b ≫ g = _
  rw [← Category.assoc r t,← Category.assoc (r ≫ t) b, h]

private abbrev u := witnessOriginalFullToCommonTop h₀ h₁ hA hdet D hD
private abbrev hu := witnessOriginalFullToCommonTop_holomorphic h₀ h₁ hA hdet D hD
abbrev witnessCommonToOriginalFullCoefficient (q : ℕ) :=
  (complexSheafUnderlying (T (U h₀ h₁ hA hdet D hD))).map
    ((holomorphicSheafDirectPullback (u h₀ h₁ hA hdet D hD) (hu h₀ h₁ hA hdet D hD)).f q)

abbrev witnessOriginalFullDegreeRead (q : ℕ) :=
  additiveHolomorphicDegreeRead (M := (V₀ : Type)) (E := E V) q

private abbrev readCommon (q : ℕ) :=
  additiveHolomorphicDegreeRead (M := (T (U h₀ h₁ hA hdet D hD) : Type)) (E := E (U h₀ h₁ hA hdet D hD)) q

private abbrev nativeOriginalDegree (q : ℕ) :=
  (complexSheafUnderlying V₀).obj
    ((Holomorphic.SheafComplex.sheafComplex (E V) V₀).X q)

abbrev witnessCommonToOriginalFullDegreeIso :=
  additivePushforwardComposition (g₁ h₀ h₁ hA hdet D hD) (f h₀ h₁ hA hdet D hD) ≪≫
    eqToIso (congrArg (fun p => P p) (witnessOriginalFullToCompactZariski_factors_common h₀ h₁ hA hdet D hD))

theorem witnessOrdinaryCommonToOriginalFull_f_read (q : ℕ) :
    (witnessOrdinaryCommonToOriginalFull h₀ h₁ hA hdet D hD).hom.f (q : ℤ) ≫
      (P (f₁ h₀ h₁ hA hdet D hD)).map (witnessOriginalFullDegreeRead q).hom =
    (P (f h₀ h₁ hA hdet D hD)).map (readCommon h₀ h₁ hA hdet D hD q).hom ≫
      (P (f h₀ h₁ hA hdet D hD)).map (witnessCommonToOriginalFullCoefficient h₀ h₁ hA hdet D hD q) ≫
      (witnessCommonToOriginalFullDegreeIso h₀ h₁ hA hdet D hD).hom.app (nativeOriginalDegree q) := by
  let p := f h₀ h₁ hA hdet D hD
  let q₀ := f₁ h₀ h₁ hA hdet D hD
  let f' := g₁ h₀ h₁ hA hdet D hD
  let e := witnessCommonToOriginalFullDegreeIso h₀ h₁ hA hdet D hD
  let eT := readCommon h₀ h₁ hA hdet D hD q
  let eV := witnessOriginalFullDegreeRead q
  let b := witnessOriginalFullHolomorphicPullback h₀ h₁ hA hdet D hD
  let n := witnessCommonToOriginalFullCoefficient h₀ h₁ hA hdet D hD q
  have h : eT.inv ≫ b.hom.f (q : ℤ) ≫ (P f').map eV.hom = n :=
    additiveHolomorphicDirectPullback_f_read (u h₀ h₁ hA hdet D hD) (hu h₀ h₁ hA hdet D hD) q
  have ht : b.hom.f (q : ℤ) ≫ (P f').map eV.hom = eT.hom ≫ n := by
    have hh := congrArg (eT.hom ≫ ·) h
    rwa [← Category.assoc, eT.hom_inv_id, Category.id_comp] at hh
  have hn := e.hom.naturality eV.hom
  change (P p).map ((P f').map eV.hom) ≫ e.hom.app (nativeOriginalDegree q) =
    e.hom.app (L₀.obj.X (q : ℤ)) ≫ (P q₀).map eV.hom at hn
  change ((P p).map (b.hom.f (q : ℤ)) ≫ e.hom.app (L₀.obj.X (q : ℤ))) ≫ (P q₀).map eV.hom =
    (P p).map eT.hom ≫ (P p).map n ≫ e.hom.app (nativeOriginalDegree q)
  rw [Category.assoc,← hn,← (P p).map_comp_assoc,ht,(P p).map_comp,Category.assoc]

def witnessCommonOriginalDegreeRead (q : ℕ) :=
  (P (f h₀ h₁ hA hdet D hD)).map (readCommon h₀ h₁ hA hdet D hD q).hom

def witnessCommonOriginalDegreePullback (q : ℕ) :=
  (P (f h₀ h₁ hA hdet D hD)).map (witnessCommonToOriginalFullCoefficient h₀ h₁ hA hdet D hD q)

def witnessCommonOriginalDegreeTransport (q : ℕ) :=
  (witnessCommonToOriginalFullDegreeIso h₀ h₁ hA hdet D hD).hom.app (nativeOriginalDegree q)

theorem witnessOrdinaryCommonToOriginalFull_f_shared (q : ℕ) :
    (witnessOrdinaryCommonToOriginalFull h₀ h₁ hA hdet D hD).hom.f (q : ℤ) ≫
      (P (f₁ h₀ h₁ hA hdet D hD)).map (witnessOriginalFullDegreeRead q).hom =
    witnessCommonOriginalDegreeRead h₀ h₁ hA hdet D hD q ≫
      witnessCommonOriginalDegreePullback h₀ h₁ hA hdet D hD q ≫
      witnessCommonOriginalDegreeTransport h₀ h₁ hA hdet D hD q :=
  witnessOrdinaryCommonToOriginalFull_f_read h₀ h₁ hA hdet D hD q

#print axioms witnessCommonOpenHolomorphicPullback
#print axioms witnessOriginalRegularCochainToCommon
#print axioms witnessCommonCochainToOriginalRegular
#print axioms witnessStrictOrdinaryOriginalFull
#print axioms witnessStrictOrdinaryOriginalFull_comp_regular
#print axioms witnessOrdinaryCommonToOriginalFull_f_read
#print axioms witnessOrdinaryCommonToOriginalFull_f_shared

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
