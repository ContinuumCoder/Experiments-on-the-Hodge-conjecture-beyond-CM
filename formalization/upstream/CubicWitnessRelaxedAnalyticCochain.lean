import MumfordUpstream.CubicWitnessRegularToRelaxedOpen
import MumfordUpstream.CubicWitnessOrdinaryToAnalyticCommonOpen
import MumfordUpstream.OpenCochainDirectImageExtension
import MumfordUpstream.ExteriorStructureTransport
import MumfordUpstream.CubicWitnessRegularAnalyticSquare

/-! The actual relaxed complex maps to the holomorphic complex
on the common complement by inverting the regular inclusion there. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.OpenCochainDirectImageExtension
open MumfordUpstream.TopologicalCochainPushforward
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Sheaf.OpenRestriction

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

private abbrev A := AddCommGrpCat.{0}
private abbrev Sh (X : TopCat.{0}) := TopCat.Sheaf A X
private abbrev pa {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward A f

local instance relaxedAnalyticDirectZero {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (pa f).PreservesZeroMorphisms := ⟨by intros; rfl⟩

private abbrev pc {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  letI : (pa f).PreservesZeroMorphisms := relaxedAnalyticDirectZero f
  (pa f).mapHomologicalComplex (.up ℤ)

private abbrev pcPlus {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  letI : (pa f).PreservesZeroMorphisms := relaxedAnalyticDirectZero f
  (pa f).mapCochainComplexPlus

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev Y' := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev O := witnessModificationComplementOpen h₀ h₁ hA hdet D hD
private abbrev W := Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) ⊤
private abbrev T := TopCat.of (↥(W h₀ h₁ hA hdet D hD))
private abbrev F := RegularSmoothness.NativeModel (U h₀ h₁ hA hdet D hD)
private abbrev S := Sh (Y h₀ h₁ hA hdet D hD).left
private abbrev f := witnessCommonComplementToZariski h₀ h₁ hA hdet D hD
private abbrev L := additiveHolomorphicPlus (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD)
private abbrev d := witnessRelaxedDifferential h₀ h₁ hA hdet D hD hForm
private abbrev v := witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm ≫
  witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm

private theorem ordinaryTwoTerm_structure {Z : Scheme.{0}} {a b : Z ⟶ complexBase} (h : a = b) :
    twoTerm (ordinaryExteriorDifferential (Over.mk a) 4) 5 =
      twoTerm (ordinaryExteriorDifferential (Over.mk b) 4) 5 := by subst b; rfl

private theorem ordinaryTwoTerm_onModification :
    twoTerm (ordinaryExteriorDifferential (Y h₀ h₁ hA hdet D hD) 4) 5 =
    twoTerm (ordinaryExteriorDifferential (Y' h₀ h₁ hA hdet D hD) 4) 5 := by
  apply ordinaryTwoTerm_structure
  exact congrArg (fun q => (witnessCompactModification h₀ h₁ hA hdet D hD).toBase ≫ q) cubicAmbient_structure_eq

private abbrev reg := twoTerm (ordinaryExteriorDifferential (Y h₀ h₁ hA hdet D hD) 4) 5

private theorem modificationStructure_eq_forCochain :
    (Y h₀ h₁ hA hdet D hD).hom = (Y' h₀ h₁ hA hdet D hD).hom :=
  congrArg (fun q => (witnessCompactModification h₀ h₁ hA hdet D hD).toBase ≫ q) cubicAmbient_structure_eq

def witnessRegularAnalyticCochainMap :
    (reg h₀ h₁ hA hdet D hD).obj ⟶ (pc (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj :=
  (ordinaryExteriorTwoTermStructureChange (modificationStructure_eq_forCochain h₀ h₁ hA hdet D hD)).hom ≫
      witnessOrdinaryTwoTermToAnalyticCommonOpen h₀ h₁ hA hdet D hD

theorem witnessRegularAnalyticCochainMap_eq_structureChange_hom
    (h : (Y h₀ h₁ hA hdet D hD).hom = (Y' h₀ h₁ hA hdet D hD).hom) :
    witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD =
      (ordinaryExteriorTwoTermStructureChange h).hom ≫
        witnessOrdinaryTwoTermToAnalyticCommonOpen h₀ h₁ hA hdet D hD := rfl

private theorem plusMap_eq_hom {A : Type*} [Category A] [Abelian A]
    {K L : CochainComplex.Plus A} (f : K ⟶ L) :
    (CochainComplex.Plus.ι A).map f = f.hom := rfl

theorem witnessRegularAnalyticCochainMap_eq_structureChange
    (h : (Y h₀ h₁ hA hdet D hD).hom = (Y' h₀ h₁ hA hdet D hD).hom) :
    witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD =
      (CochainComplex.Plus.ι (S h₀ h₁ hA hdet D hD)).map
        (ordinaryExteriorTwoTermStructureChange h) ≫
          witnessOrdinaryTwoTermToAnalyticCommonOpen h₀ h₁ hA hdet D hD := by
  exact (witnessRegularAnalyticCochainMap_eq_structureChange_hom h₀ h₁ hA hdet D hD h).trans
    (congrArg (· ≫ witnessOrdinaryTwoTermToAnalyticCommonOpen h₀ h₁ hA hdet D hD)
      (plusMap_eq_hom (ordinaryExteriorTwoTermStructureChange h)).symm)

private def analyticToCommonZariski :
    T h₀ h₁ hA hdet D hD ⟶ (Opens.toTopCat (TopCat.of (Y h₀ h₁ hA hdet D hD).left)).obj (O h₀ h₁ hA hdet D hD) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ ≫ Analytification.Base.analytificationMap (U h₀ h₁ hA hdet D hD)

private abbrev ξ := analyticToCommonZariski h₀ h₁ hA hdet D hD
private abbrev j := (O h₀ h₁ hA hdet D hD).inclusion'
private theorem analyticMap_factors :
    ξ h₀ h₁ hA hdet D hD ≫ j h₀ h₁ hA hdet D hD = f h₀ h₁ hA hdet D hD := by
  rw [show f h₀ h₁ hA hdet D hD = TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩ ≫
    Analytification.Base.analytificationMap (U h₀ h₁ hA hdet D hD) ≫
      (witnessModificationComplementInclusion h₀ h₁ hA hdet D hD).left.base from rfl]
  exact Category.assoc _ _ _

private def directCompositionIso :
    (pc (j h₀ h₁ hA hdet D hD)).obj
      ((pc (ξ h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj) ≅
        (pc (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj := by
  let q := ξ h₀ h₁ hA hdet D hD
  let r := j h₀ h₁ hA hdet D hD
  let K := (L h₀ h₁ hA hdet D hD).obj
  exact additivePushforwardCochainComposition q r K ≪≫
    eqToIso (congrArg (fun m => (pc m).obj K) (analyticMap_factors h₀ h₁ hA hdet D hD))

private abbrev V := (CochainComplex.Plus.ι (S h₀ h₁ hA hdet D hD)).map (v h₀ h₁ hA hdet D hD hForm)

private def relaxedMap :
    (twoTerm (d h₀ h₁ hA hdet D hD hForm) 5).obj ⟶
      (pc (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj := by
  let e := directCompositionIso h₀ h₁ hA hdet D hD
  let m := witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD ≫ e.inv
  exact extendCochainToDirectImage (O h₀ h₁ hA hdet D hD) (V h₀ h₁ hA hdet D hD hForm)
    (witnessRegularToRelaxedOnOpen_isIso h₀ h₁ hA hdet D hD hForm) m ≫ e.hom

def witnessRelaxedAnalyticCochain :
    twoTerm (d h₀ h₁ hA hdet D hD hForm) 5 ⟶
      (pcPlus (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD) :=
  (CochainComplex.Plus.fullyFaithfulι (S h₀ h₁ hA hdet D hD)).preimage
    (relaxedMap h₀ h₁ hA hdet D hD hForm)

theorem witnessRelaxedAnalyticCochain_regular :
    V h₀ h₁ hA hdet D hD hForm ≫ (witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm).hom =
      witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD := by
  let e := directCompositionIso h₀ h₁ hA hdet D hD
  let m := witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD
  let r := V h₀ h₁ hA hdet D hD hForm
  let hh := witnessRegularToRelaxedOnOpen_isIso h₀ h₁ hA hdet D hD hForm
  change r ≫ extendCochainToDirectImage (O h₀ h₁ hA hdet D hD) r hh (m ≫ e.inv) ≫ e.hom = m
  rw [← Category.assoc,comp_extendCochainToDirectImage,Category.assoc,e.inv_hom_id,Category.comp_id]

theorem witnessRelaxedAnalyticCochain_f_unique (n : ℤ)
    (c : (twoTerm (d h₀ h₁ hA hdet D hD hForm) 5).obj.X n ⟶
      ((pc (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj).X n)
    (hc : (V h₀ h₁ hA hdet D hD hForm).f n ≫ c = (witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD).f n) :
    (witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm).hom.f n = c := by
  let e := directCompositionIso h₀ h₁ hA hdet D hD
  let m := witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD
  let r := V h₀ h₁ hA hdet D hD hForm
  let hh := witnessRegularToRelaxedOnOpen_isIso h₀ h₁ hA hdet D hD hForm
  have hc' : r.f n ≫ (c ≫ e.inv.f n) = (m ≫ e.inv).f n := by
    rw [← Category.assoc,hc,comp_f]
  have h := extendCochainToDirectImage_f_unique (O h₀ h₁ hA hdet D hD) r hh (m ≫ e.inv) n
    (c ≫ e.inv.f n) hc'
  change (extendCochainToDirectImage (O h₀ h₁ hA hdet D hD) r hh (m ≫ e.inv)).f n ≫ e.hom.f n = c
  rw [h,Category.assoc]
  have he : e.inv.f n ≫ e.hom.f n = 𝟙 _ := by
    let K : CochainComplex (S h₀ h₁ hA hdet D hD) ℤ :=
      (pc (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD).obj
    exact congrArg (fun k : K ⟶ K => k.f n) e.inv_hom_id
  rw [he,Category.comp_id]

private abbrev r :=
  (CochainComplex.Plus.ι (S h₀ h₁ hA hdet D hD)).map
    (witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm)
private abbrev t := witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm
private abbrev C₂ := (witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).X₂

/-- The ordinary comparison of the strict logarithmic complex is the
unique extension of the ordinary exterior realization on the common open. -/
theorem witnessStrictAnalyticCommonCochain_unique
    (c : C₂ h₀ h₁ hA hdet D hD hForm ⟶
      (pcPlus (f h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD))
    (hc : r h₀ h₁ hA hdet D hD hForm ≫ c.hom =
      witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD) :
    c = t h₀ h₁ hA hdet D hD hForm ≫ witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm := by
  let e := directCompositionIso h₀ h₁ hA hdet D hD
  let a := r h₀ h₁ hA hdet D hD hForm
  let b := witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm
  let s := (t h₀ h₁ hA hdet D hD hForm).hom ≫ b.hom
  let hh := witnessRegularToCompactLogOnOpen_isIso h₀ h₁ hA hdet D hD hForm
  have hs : a ≫ s = witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD := by
    rw [← Category.assoc]
    exact witnessRelaxedAnalyticCochain_regular h₀ h₁ hA hdet D hD hForm
  have hk : c.hom ≫ e.inv = s ≫ e.inv := by
    apply cochainToDirectImage_ext (O h₀ h₁ hA hdet D hD) a hh
    rw [← Category.assoc a,← Category.assoc a,hc,hs]
  apply (CochainComplex.Plus.ι (S h₀ h₁ hA hdet D hD)).map_injective
  change c.hom = s
  exact (cancel_mono e.inv).mp hk

private abbrev originalFull := TopCat.of (schemeComplexPoints witnessOriginalComplementOver)
private abbrev fullMap := witnessOriginalFullToCompactZariski h₀ h₁ hA hdet D hD
private abbrev fullDirect := TopCat.Sheaf.pushforward Ab (fullMap h₀ h₁ hA hdet D hD)

theorem witnessStrictOriginalAnalyticDegree_ext (n : ℤ)
    {Q : originalFull.Sheaf Ab}
    {a b : (C₂ h₀ h₁ hA hdet D hD hForm).obj.X n ⟶ (fullDirect h₀ h₁ hA hdet D hD).obj Q}
    (h : (r h₀ h₁ hA hdet D hD hForm).f n ≫ a = (r h₀ h₁ hA hdet D hD hForm).f n ≫ b) :
    a = b := by
  let z := witnessOriginalFullToCommonTopHom h₀ h₁ hA hdet D hD
  let g := z ≫ ξ h₀ h₁ hA hdet D hD
  let o := O h₀ h₁ hA hdet D hD
  let k := j h₀ h₁ hA hdet D hD
  let t := fullMap h₀ h₁ hA hdet D hD
  have he : g ≫ k = t := by
    change (z ≫ ξ h₀ h₁ hA hdet D hD) ≫ j h₀ h₁ hA hdet D hD = _
    rw [Category.assoc,analyticMap_factors]
    exact witnessOriginalFullToCompactZariski_factors_common h₀ h₁ hA hdet D hD
  let P₀ := fun {X Y : TopCat.{0}} (u : X ⟶ Y) => TopCat.Sheaf.pushforward Ab u
  let e := additivePushforwardComposition g k ≪≫ eqToIso (congrArg (fun u => P₀ u) he)
  let I := o.isOpenEmbedding.sheafPullback Ab
  let v := r h₀ h₁ hA hdet D hD hForm
  letI : I.Additive := TopCat.openSheafRestriction_additive _ o
  letI : I.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive I
  letI : IsIso ((I.mapHomologicalComplex (.up ℤ)).map v) :=
    witnessRegularToCompactLogOnOpen_isIso h₀ h₁ hA hdet D hD hForm
  letI : IsIso (I.map (v.f n)) :=
    (HomologicalComplex.eval _ _ n).map_isIso ((I.mapHomologicalComplex (.up ℤ)).map v)
  let e₀ := e.app Q
  letI : IsIso e₀.inv := e₀.isIso_inv
  apply (cancel_mono e₀.inv).mp
  apply openDirectImageHom_ext o (v.f n)
  simpa only [← Category.assoc] using congrArg (· ≫ e₀.inv) h

#print axioms witnessRelaxedAnalyticCochain_regular
#print axioms witnessRegularAnalyticCochainMap_eq_structureChange
#print axioms witnessRegularAnalyticCochainMap_eq_structureChange_hom
#print axioms witnessRelaxedAnalyticCochain_f_unique
#print axioms witnessStrictAnalyticCommonCochain_unique
#print axioms witnessStrictOriginalAnalyticDegree_ext

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
