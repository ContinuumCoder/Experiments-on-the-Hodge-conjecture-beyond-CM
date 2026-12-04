import MumfordUpstream.CubicAmbientAnalyticSign
import MumfordUpstream.CubicDivisorLocalOrientation
import MumfordUpstream.CubicNormalSupportSheaf
import MumfordUpstream.RelativeSupportPullback

/-! # The actual deck sign preserves the complex normal orientation -/

namespace MumfordUpstream.CubicSignOrientation

open CategoryTheory TopologicalSpace Set Opposite
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.DivisorOrientationOverlap
open MumfordUpstream.CubicNormalSupportSheaf MumfordUpstream.RationalOrientationSheaf
open MumfordUpstream.RelativeSupportPullback
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.SupportCoefficientNormalization
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev Z := Set.range witnessInclusion
private abbrev punctured := ({0} : Set ℂ)ᶜ

private theorem sign_preserves_cubic : ∀ x : ambientTop, ambientSignHomeomorphism x ∈ Z ↔ x ∈ Z := by
  intro x
  constructor
  · rintro ⟨y, hy⟩
    have h := witnessInclusion_equivariant y
    rw [hy] at h
    exact ⟨compactWitnessInvolution y, h.trans (ambientSignHomeomorphism.apply_symm_apply x)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨compactWitnessInvolution y, witnessInclusion_equivariant y⟩

/-- The actual deck action on one invariant projective chart. -/
def ambientParameterChartSign (a : AmbientChartIndex) : TopCat.of (ambientChartOpen a) ⟶ TopCat.of (ambientChartOpen a) :=
  TopCat.ofHom ⟨fun y => ⟨ambientSignHomeomorphism y.val, ambientSignHomeomorphism_mem_chart a y.property⟩,
    (ambientSignHomeomorphism.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem ambientParameterChartSign_mapsTo (a : AmbientChartIndex) :
    MapsTo (ambientParameterChartSign a) (relativeOpenSubspace Zᶜ (ambientChartOpen a))
      (relativeOpenSubspace Zᶜ (ambientChartOpen a)) := by
  intro y hy hz
  exact hy ((sign_preserves_cubic y.val).mp hz)

/-- Pullback by the sign on a chart fixes the actual local relative normal class.
The chart equation scales by the cube of the nonzero projective-pivot sign. -/
theorem chartSign_preserves_divisorEquationClass (a : AmbientChartIndex) (n : ℕ)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) :
    relativeSingularCohomologyMap Q (ambientParameterChartSign a) (ambientParameterChartSign_mapsTo a) n
        (@divisorEquationClass ambientTop Z (ambientChartOpen a) n (ambientEquationOnOpen a) (ambientEquationOnOpen_mapsTo a) α) =
      @divisorEquationClass ambientTop Z (ambientChartOpen a) n (ambientEquationOnOpen a) (ambientEquationOnOpen_mapsTo a) α := by
  let X := TopCat.of (ambientChartOpen a)
  let f := ambientEquationOnOpen a
  let g := ambientParameterChartSign a
  let c := fibreSignCoefficient a.2 ^ 3
  let s : X ⟶ TopCat.of ℂ := TopCat.ofHom ⟨fun _ => c, continuous_const⟩
  let U := relativeOpenSubspace Zᶜ (ambientChartOpen a)
  let hf := ambientEquationOnOpen_mapsTo a
  let hg := ambientParameterChartSign_mapsTo a
  let hgf : MapsTo (g ≫ f) U punctured := fun y hy => hf (hg hy)
  have hc : c ≠ 0 := pow_ne_zero _ (fibreSignCoefficient_ne_zero a.2)
  have hmul (y : X) : (g ≫ f) y = s y * f y := by
    change ambientDefiningFunction a (ambientAnalyticChart a (ambientSignHomeomorphism y.val)) =
      c * ambientDefiningFunction a (ambientAnalyticChart a y.val)
    rw [ambientAnalyticChart_sign a y.property, ambientDefiningFunction_modelSign]
  have hsame := relativeCohomologyMap_mul_close_factor U f s (g ≫ f) hf hgf hmul c hc (by
    intro y
    change ‖c - c‖ < ‖c‖
    simpa using norm_pos_iff.mpr hc) n
  let hcomp := relativeSingularCohomologyMap_comp Q g f hg hf n
  exact (ConcreteCategory.congr_hom hcomp α).trans (ConcreteCategory.congr_hom hsame.symm α)

private abbrev C := ModuleCat.{0} ℚ
private abbrev P (n : ℕ) := relativeCohomologyPresheaf Q ambientTop Zᶜ n
private abbrev e : ambientTop ⟶ ambientTop := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom
private abbrev ePre (W : Opens ambientTop) := (Opens.map e).obj W

private theorem e_preserves_complement : MapsTo e Zᶜ Zᶜ := fun x hx hy => hx ((sign_preserves_cubic x).mp hy)

private theorem chartPreimage_le (a : AmbientChartIndex) : ePre (ambientChartOpen a) ≤ ambientChartOpen a := by
  intro x hx
  have h := ambientSignHomeomorphism_mem_chart a hx
  exact (ambientSignHomeomorphism.apply_symm_apply x) ▸ h

private theorem preimageChart_sign_class (a : AmbientChartIndex) (n : ℕ)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) :
    (relativeSupportPresheafPullback e Z Z e_preserves_complement n).app (op (ambientChartOpen a))
        (localRelativeClass a n α) =
      (P n).map (homOfLE (chartPreimage_le a)).op (localRelativeClass a n α) := by
  let W := ambientChartOpen a
  let U := ePre W
  let j := (Opens.toTopCat ambientTop).map (homOfLE (chartPreimage_le a))
  let g := ambientParameterChartSign a
  let f := inverseImageOpenMap e W
  let h := ambientParameterChartSign_mapsTo a
  let hj : MapsTo j (relativeOpenSubspace Zᶜ U) (relativeOpenSubspace Zᶜ W) := fun _ hy => hy
  have hfg : f = j ≫ g := by apply TopCat.hom_ext; apply ContinuousMap.ext; intro x; rfl
  let x := localRelativeClass a n α
  have q := relativeMap_congr hfg
    (show MapsTo f (relativeOpenSubspace Zᶜ U) (relativeOpenSubspace Zᶜ W) from fun _ hy => e_preserves_complement hy)
    (fun z hz => h (hj hz)) n
  have hn := relativeSingularCohomologyMap_comp Q j g hj h n
  change relativeSingularCohomologyMap Q f (fun _ hy => e_preserves_complement hy) n x =
    relativeSingularCohomologyMap Q j hj n x
  calc
    _ = (relativeSingularCohomologyMap Q g h n ≫ relativeSingularCohomologyMap Q j hj n) x :=
        ConcreteCategory.congr_hom (q.trans hn.symm) x
    _ = _ := congrArg (fun s => relativeSingularCohomologyMap Q j hj n s)
      (chartSign_preserves_divisorEquationClass a n α)

/-- Pullback by the actual sign on the ambient relative cohomology sheaf. -/
def signRelativeSheafPullback (n : ℕ) : ambientDivisorCohomologySheaf n ⟶
    (TopCat.Sheaf.pushforward C e).obj (ambientDivisorCohomologySheaf n) :=
  relativeSupportSheafPullback e Z Z e_preserves_complement n

private theorem signRelativeSheaf_class_onChart (a : AmbientChartIndex) (n : ℕ)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) :
    (signRelativeSheafPullback n).hom.app (op (ambientChartOpen a)) (localOrientationClass n α a) =
      (ambientDivisorCohomologySheaf n).presheaf.map (homOfLE (chartPreimage_le a)).op (localOrientationClass n α a) := by
  let W := ambientChartOpen a
  let U := ePre W
  let F := ambientDivisorCohomologySheaf n
  let u := divisorSheafificationUnit n
  let s := localRelativeClass a n α
  let f := signRelativeSheafPullback n
  have hh : (u ≫ f.hom).app (op W) =
      (relativeSupportPresheafPullback e Z Z e_preserves_complement n).app (op W) ≫ u.app (op U) :=
    congrArg (fun x => x.app (op W)) (relativeSupportSheafPullback_unit e Z Z e_preserves_complement n)
  have h₁ := ConcreteCategory.congr_hom hh s
  have h₂ := preimageChart_sign_class a n α
  have h₃ := ConcreteCategory.congr_hom (u.naturality (homOfLE (chartPreimage_le a)).op) s
  exact h₁.trans ((congrArg (fun r => u.app (op U) r) h₂).trans h₃)

/-- The geometric deck pullback fixes the global complex normal orientation class. -/
theorem signRelativeSheaf_preserves_globalOrientation :
    (signRelativeSheafPullback 2).hom.app (op ⊤) compactCubicDivisorOrientation = compactCubicDivisorOrientation := by
  let F := ambientDivisorCohomologySheaf 2
  let v := compactCubicDivisorOrientation
  let f := signRelativeSheafPullback 2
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
    rw [← h, compactCubicDivisorOrientation_restrict a, signRelativeSheaf_class_onChart]
    change F.presheaf.map j.op (localOrientationClass 2 normalLineOrientation a) = _
    rw [← compactCubicDivisorOrientation_restrict a]
    exact (ConcreteCategory.congr_hom (F.presheaf.map_comp i.op j.op) v).symm
  calc
    _ = F.presheaf.germ U x hu (F.presheaf.map (j ≫ i).op w) :=
      (F.presheaf.germ_res_apply (j ≫ i) x hu w).symm
    _ = F.presheaf.germ U x hu (F.presheaf.map (j ≫ i).op v) :=
      congrArg (fun s => F.presheaf.germ U x hu s) hc
    _ = _ := F.presheaf.germ_res_apply (j ≫ i) x hu v

/-- The normalized sheaf map determined by the complex orientation intertwines
the actual deck pullbacks of the constant sheaf and the ambient support line. -/
theorem compactCubicOrientationMap_sign :
    compactCubicOrientationMap ≫ signRelativeSheafPullback 2 =
      constantSheafRestriction e ≫ (rationalSheafPushforward e).map compactCubicOrientationMap := by
  let F := ambientDivisorCohomologySheaf 2
  let E := rationalSheafPushforward e
  let f := compactCubicOrientationMap
  let r := signRelativeSheafPullback 2
  let b := constantSheafRestriction e
  let η := toSheafify (Opens.grothendieckTopology ambientTop)
    ((Functor.const (Opens ambientTop)ᵒᵖ).obj Q)
  let s := η.app (op (⊤ : Opens ambientTop)) (1 : ℚ)
  have hf : f.hom.app (op ⊤) s = compactCubicDivisorOrientation := by
    have h := ConcreteCategory.congr_hom (sectionConstantMap_unit F compactCubicDivisorOrientation) (1 : ℚ)
    exact h.trans (one_smul ℚ _)
  have hb : b.hom.app (op ⊤) s = s := by
    have h := congrArg (fun k => k.app (op (⊤ : Opens ambientTop))) (rationalConstantRestriction_unit e)
    exact ConcreteCategory.congr_hom h (1 : ℚ)
  apply constantSheaf_hom_ext_one
  change r.hom.app (op ⊤) (f.hom.app (op ⊤) s) = f.hom.app (op ⊤) (b.hom.app (op ⊤) s)
  rw [hf, hb, hf]
  exact signRelativeSheaf_preserves_globalOrientation

#print axioms chartSign_preserves_divisorEquationClass
#print axioms signRelativeSheaf_preserves_globalOrientation
#print axioms compactCubicOrientationMap_sign

end

end MumfordUpstream.CubicSignOrientation
