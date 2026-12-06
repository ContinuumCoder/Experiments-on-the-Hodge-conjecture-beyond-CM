import MumfordUpstream.CubicFamilyRelativeDeck
import MumfordUpstream.CubicSignOrientation

/-! The pullback by the actual covering involution fixes the intrinsic
normal orientation of every moving cubic in the family. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Opposite Set TopologicalSpace
open Mumford.CubicPlaneConfiguration
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicSignOrientation
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.DivisorOrientationOverlap
open MumfordUpstream.CubicNormalSupportSheaf MumfordUpstream.RationalOrientationSheaf
open MumfordUpstream.RelativeSupportPullback
open MumfordUpstream.SupportCoefficientNormalization
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.{0} ℚ
private abbrev Z (q : CubicPlaneParameter) := range (cubicFamilyClosedInclusion q)
private abbrev P (q : CubicPlaneParameter) := relativeCohomologyPresheaf Q ambientTop (Z q)ᶜ 2
private abbrev e : ambientTop ⟶ ambientTop := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom
private abbrev ePre (W : Opens ambientTop) := (Opens.map e).obj W
private abbrev punctured := ({0} : Set ℂ)ᶜ

theorem cubicFamilyAmbientDeck_mapsTo_complement (q : CubicPlaneParameter) : MapsTo e (Z q)ᶜ (Z q)ᶜ := by
  intro x hx hx'
  apply hx
  rw [show Z q = _ from cubicFamilyClosedInclusion_range q] at hx' ⊢
  exact (ambientSign_mem_cubicAnalyticLocus_iff _ x).mp hx'

private theorem chartSign_mapsTo (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    MapsTo (ambientParameterChartSign a) (relativeOpenSubspace (Z q)ᶜ (ambientChartOpen a))
      (relativeOpenSubspace (Z q)ᶜ (ambientChartOpen a)) :=
  fun _ h => cubicFamilyAmbientDeck_mapsTo_complement q h

private theorem chartPreimage_le (a : AmbientChartIndex) : ePre (ambientChartOpen a) ≤ ambientChartOpen a := by
  intro x hx
  have h := ambientSignHomeomorphism_mem_chart a hx
  exact (ambientSignHomeomorphism.apply_symm_apply x) ▸ h

/-- The normalized complex-line generator is fixed on each actual chart.
The changing projective pivot scales its normal equation by a nonzero cube. -/
theorem cubicFamilyChartDeck_preserves_normalClass (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    relativeSingularCohomologyMap Q (ambientParameterChartSign a) (chartSign_mapsTo q a) 2
      (cubicFamilyLocalNormalClass q a) = cubicFamilyLocalNormalClass q a := by
  let X := TopCat.of (ambientChartOpen a)
  let f := cubicFamilyEquationOnOpen q a
  let g := ambientParameterChartSign a
  let c := fibreSignCoefficient a.2 ^ 3
  let s : X ⟶ TopCat.of ℂ := TopCat.ofHom ⟨fun _ => c, continuous_const⟩
  let U := relativeOpenSubspace (Z q)ᶜ (ambientChartOpen a)
  let hf := cubicFamilyEquationOnOpen_mapsTo q a
  let hg := chartSign_mapsTo q a
  let hgf : MapsTo (g ≫ f) U punctured := fun y hy => hf (hg hy)
  have hc : c ≠ 0 := pow_ne_zero _ (fibreSignCoefficient_ne_zero a.2)
  have hmul (y : X) : (g ≫ f) y = s y * f y := by
    let A := coefficients q.rows q.2
    change cubicAnalyticEquation A a (ambientAnalyticChart a (ambientSignHomeomorphism y.val)) =
      c * cubicAnalyticEquation A a (ambientAnalyticChart a y.val)
    rw [ambientAnalyticChart_sign a y.property, cubicAnalyticEquation_modelSign]
  have hsame := relativeCohomologyMap_mul_close_factor U f s (g ≫ f) hf hgf hmul c hc (by
    intro y
    change ‖c - c‖ < ‖c‖
    simpa using norm_pos_iff.mpr hc) 2
  have hcomp := relativeSingularCohomologyMap_comp Q g f hg hf 2
  exact (ConcreteCategory.congr_hom hcomp normalLineOrientation).trans
    (ConcreteCategory.congr_hom hsame.symm normalLineOrientation)

private theorem preimageChart_deck_class (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    (relativeSupportPresheafPullback e (Z q) (Z q) (cubicFamilyAmbientDeck_mapsTo_complement q) 2).app
        (op (ambientChartOpen a)) (cubicFamilyLocalNormalClass q a) =
      (P q).map (homOfLE (chartPreimage_le a)).op (cubicFamilyLocalNormalClass q a) := by
  let W := ambientChartOpen a
  let U := ePre W
  let j := (Opens.toTopCat ambientTop).map (homOfLE (chartPreimage_le a))
  let g := ambientParameterChartSign a
  let f := inverseImageOpenMap e W
  let h := chartSign_mapsTo q a
  let hj : MapsTo j (relativeOpenSubspace (Z q)ᶜ U) (relativeOpenSubspace (Z q)ᶜ W) := fun _ hy => hy
  have hfg : f = j ≫ g := by apply TopCat.hom_ext; apply ContinuousMap.ext; intro x; rfl
  have hcongr := relativeMap_congr hfg
    (show MapsTo f (relativeOpenSubspace (Z q)ᶜ U) (relativeOpenSubspace (Z q)ᶜ W) from
      fun _ hy => cubicFamilyAmbientDeck_mapsTo_complement q hy) (fun z hz => h (hj hz)) 2
  have hn := relativeSingularCohomologyMap_comp Q j g hj h 2
  let x := cubicFamilyLocalNormalClass q a
  change relativeSingularCohomologyMap Q f (fun _ hy => cubicFamilyAmbientDeck_mapsTo_complement q hy) 2 x =
    relativeSingularCohomologyMap Q j hj 2 x
  calc
    _ = (relativeSingularCohomologyMap Q g h 2 ≫ relativeSingularCohomologyMap Q j hj 2) x :=
        ConcreteCategory.congr_hom (hcongr.trans hn.symm) x
    _ = _ := congrArg (fun r => relativeSingularCohomologyMap Q j hj 2 r)
      (cubicFamilyChartDeck_preserves_normalClass q a)

def cubicFamilyRelativeSheafDeck (q : CubicPlaneParameter) : cubicFamilyRelativeSheaf q 2 ⟶
    (TopCat.Sheaf.pushforward C e).obj (cubicFamilyRelativeSheaf q 2) :=
  relativeSupportSheafPullback e (Z q) (Z q) (cubicFamilyAmbientDeck_mapsTo_complement q) 2

private theorem chartSheafDeck_preserves_class (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    (cubicFamilyRelativeSheafDeck q).hom.app (op (ambientChartOpen a))
      ((cubicFamilyRelativeSheafUnit q 2).app _ (cubicFamilyLocalNormalClass q a)) =
    (cubicFamilyRelativeSheaf q 2).presheaf.map (homOfLE (chartPreimage_le a)).op
      ((cubicFamilyRelativeSheafUnit q 2).app _ (cubicFamilyLocalNormalClass q a)) := by
  let W := ambientChartOpen a
  let U := ePre W
  let u := cubicFamilyRelativeSheafUnit q 2
  let s := cubicFamilyLocalNormalClass q a
  let f := cubicFamilyRelativeSheafDeck q
  have hh : (u ≫ f.hom).app (op W) =
      (relativeSupportPresheafPullback e (Z q) (Z q) (cubicFamilyAmbientDeck_mapsTo_complement q) 2).app
        (op W) ≫ u.app (op U) :=
    congrArg (fun x => x.app (op W)) (relativeSupportSheafPullback_unit e (Z q) (Z q)
      (cubicFamilyAmbientDeck_mapsTo_complement q) 2)
  have h₁ := ConcreteCategory.congr_hom hh s
  have h₃ := ConcreteCategory.congr_hom (u.naturality (homOfLE (chartPreimage_le a)).op) s
  exact h₁.trans ((congrArg (fun r => u.app (op U) r) (preimageChart_deck_class q a)).trans h₃)

/-- The actual deck action on the global relative support sheaf fixes the
orientation chosen by the complex equations. -/
theorem cubicFamilyRelativeSheafDeck_preserves_orientation (q : CubicPlaneParameter) :
    (cubicFamilyRelativeSheafDeck q).hom.app (op ⊤) (cubicFamilyGlobalOrientation q) =
      cubicFamilyGlobalOrientation q := by
  let F := cubicFamilyRelativeSheaf q 2
  let v := cubicFamilyGlobalOrientation q
  let f := cubicFamilyRelativeSheafDeck q
  let w : F.presheaf.obj (op (⊤ : Opens ambientTop)) := f.hom.app (op ⊤) v
  change w = v
  apply TopCat.Presheaf.section_ext F (U := (⊤ : Opens ambientTop))
  intro x hx
  obtain ⟨a, ha⟩ := ambientAnalyticCharts_cover (e x)
  let W := ambientChartOpen a
  let U := ePre W
  have hu : x ∈ U := ha
  let i : W ⟶ ⊤ := homOfLE le_top
  let j : U ⟶ W := homOfLE (chartPreimage_le a)
  have h := ConcreteCategory.congr_hom (f.hom.naturality i.op) v
  change f.hom.app (op W) (F.presheaf.map i.op v) = F.presheaf.map (j ≫ i).op w at h
  have hc : F.presheaf.map (j ≫ i).op w = F.presheaf.map (j ≫ i).op v := by
    rw [← h, cubicFamilyGlobalOrientation_restrict q a, chartSheafDeck_preserves_class]
    change F.presheaf.map j.op ((cubicFamilyRelativeSheafUnit q 2).app _ (cubicFamilyLocalNormalClass q a)) = _
    rw [← cubicFamilyGlobalOrientation_restrict q a]
    exact (ConcreteCategory.congr_hom (F.presheaf.map_comp i.op j.op) v).symm
  calc
    _ = F.presheaf.germ U x hu (F.presheaf.map (j ≫ i).op w) :=
      (F.presheaf.germ_res_apply (j ≫ i) x hu w).symm
    _ = F.presheaf.germ U x hu (F.presheaf.map (j ≫ i).op v) :=
      congrArg (fun r => F.presheaf.germ U x hu r) hc
    _ = _ := F.presheaf.germ_res_apply (j ≫ i) x hu v

/-- The normalized map from the constant sheaf intertwines the two actual
relative pullbacks throughout the family. -/
theorem cubicFamilyOrientationMap_deck (q : CubicPlaneParameter) :
    cubicFamilyOrientationMap q ≫ cubicFamilyRelativeSheafDeck q =
      constantSheafRestriction e ≫ (rationalSheafPushforward e).map (cubicFamilyOrientationMap q) := by
  let F := cubicFamilyRelativeSheaf q 2
  let f := cubicFamilyOrientationMap q
  let r := cubicFamilyRelativeSheafDeck q
  let b := constantSheafRestriction e
  let η := toSheafify (Opens.grothendieckTopology ambientTop)
    ((Functor.const (Opens ambientTop)ᵒᵖ).obj Q)
  let s := η.app (op (⊤ : Opens ambientTop)) (1 : ℚ)
  have hf : f.hom.app (op ⊤) s = cubicFamilyGlobalOrientation q := by
    have h := ConcreteCategory.congr_hom (sectionConstantMap_unit F (cubicFamilyGlobalOrientation q)) (1 : ℚ)
    exact h.trans (one_smul ℚ _)
  have hb : b.hom.app (op ⊤) s = s := by
    have h := congrArg (fun k => k.app (op (⊤ : Opens ambientTop))) (rationalConstantRestriction_unit e)
    exact ConcreteCategory.congr_hom h (1 : ℚ)
  apply constantSheaf_hom_ext_one
  change r.hom.app (op ⊤) (f.hom.app (op ⊤) s) = f.hom.app (op ⊤) (b.hom.app (op ⊤) s)
  rw [hf,hb,hf]
  exact cubicFamilyRelativeSheafDeck_preserves_orientation q

#print axioms cubicFamilyChartDeck_preserves_normalClass
#print axioms cubicFamilyRelativeSheafDeck_preserves_orientation
#print axioms cubicFamilyOrientationMap_deck

end

end MumfordUpstream.CubicAmbientTopology
