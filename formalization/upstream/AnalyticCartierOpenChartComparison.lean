import MumfordUpstream.AnalyticCartierComplementAdjunction
import MumfordUpstream.AnalyticPushforwardComposition

/-! The global analytic Cartier realization and the literal fraction on
a chart agree after restriction to the actual common complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.AnalyticPoleComplementMap
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

variable {Y V Z W : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  [IsIntegral V.left] [Smooth V.hom] [IsIntegral Z.left] [Smooth Z.hom]
  [IsIntegral W.left] [Smooth W.hom]
  (j : V ⟶ Y) (j' : W ⟶ Z) (f : Z ⟶ Y) (u : W ⟶ V)
  [IsOpenImmersion j.left] [IsOpenImmersion j'.left] [IsOpenImmersion f.left]
  (hcomm : u ≫ j = j' ≫ f)

private abbrev L (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev J {A B : Over complexBase} [IsIntegral A.left] [Smooth A.hom] [IsIntegral B.left] [Smooth B.hom]
    (a : A ⟶ B) := ModulePushforwardSquare.analyticHolomorphicModulePushforward a
private abbrev Ω (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (q : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q
private abbrev N (X : Over complexBase) (q : ℕ) := exteriorModuleSheaf X q
private abbrev A (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (q : ℕ) :=
  Analytification.Term.analytifiedExteriorHolomorphicIso X q
private abbrev d := analyticOpenModuleRestrictionAdjunction f
private abbrev F := analyticOpenModuleRestriction f
private abbrev t := j' ≫ f

private def analyticPushforwardCongr {p p' : W ⟶ Y} (h : p = p') : J p ≅ J p' :=
  eqToIso (congrArg J h)

private theorem holomorphicExteriorToPushforward_congr {p p' : W ⟶ Y} (h : p = p') (q : ℕ) :
    holomorphicExteriorToPushforward p q ≫ (analyticPushforwardCongr h).hom.app (Ω W q) =
      holomorphicExteriorToPushforward p' q := by
  subst p'
  simp [analyticPushforwardCongr]

variable {D D' : Scheme.{0}} (i : D ⟶ Y.left) (i' : D' ⟶ Z.left) (q : ℕ)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (hI' : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i'))
  (h : ∀ x : D, i x ∉ j.left.opensRange) (h' : ∀ x : D', i' x ∉ j'.left.opensRange)

private abbrev M := cartierLogModule Y i q hI
private abbrev M' := cartierLogModule Z i' q hI'
private abbrev r := regularToCartierLogModule Y i q hI
private abbrev r' := regularToCartierLogModule Z i' q hI'
private abbrev R := Scheme.Modules.restrictFunctor f.left

variable (a : (R f).obj (M i q hI) ≅ M' i' q hI')
  (ha : (R f).map (r i q hI) ≫ a.hom =
    (Exterior.OpenSheaf.exteriorOpenSheafIso f q).hom ≫ r' i' q hI')

def analyticCartierOpenChartIso : (F f).obj ((L Y).obj (M i q hI)) ≅ (L Z).obj (M' i' q hI') :=
  (analytificationRestrictIso f).app _ ≪≫ (L Z).mapIso a

include ha in
private theorem analyticCartierOpenChart_adjunct_comp_regular :
    (L Y).map (r i q hI) ≫ (d f).homEquiv _ _
      ((analyticCartierOpenChartIso f i i' q hI hI' a).hom ≫
        analyticCartierLogComplementMap j' i' q hI' h') =
    (A Y q).hom ≫ holomorphicExteriorToPushforward f q ≫
      (J f).map (holomorphicExteriorToPushforward j' q) := by
  let M₀ := M i q hI
  let r₀ := r i q hI
  let r₁ := r' i' q hI'
  let v := Exterior.OpenSheaf.exteriorOpenSheafIso f q
  let e := analytificationRestrictIso f
  let m := analyticCartierLogComplementMap j' i' q hI' h'
  let b := analyticCartierOpenChartIso f i i' q hI hI' a
  let g := holomorphicExteriorToPushforward j' q
  have hb : (F f).map ((L Y).map r₀) ≫ b.hom =
      e.hom.app (N Y q) ≫ (L Z).map v.hom ≫ (L Z).map r₁ := by
    have hn : (F f).map ((L Y).map r₀) ≫ e.hom.app M₀ =
      e.hom.app (N Y q) ≫ (L Z).map ((R f).map r₀) := e.hom.naturality r₀
    change (F f).map ((L Y).map r₀) ≫ e.hom.app M₀ ≫ (L Z).map a.hom = _
    rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp, ha, Functor.map_comp]
  have hAdj : (d f).homEquiv _ _
      (e.hom.app (N Y q) ≫ (L Z).map v.hom ≫ (A Z q).hom) =
      (A Y q).hom ≫ holomorphicExteriorToPushforward f q := by
    rw [← analyticPoleComplementMap_openAdjunct f (N Y q) q v.hom,
      exteriorModuleSheafToPushforward_eq_openAdjunct, analyticPoleComplementMap_ordinary_pullback]
  let F₀ := F f
  let e₀ := e.hom.app (N Y q)
  let r₀' := (L Y).map r₀
  let r₁' := (L Z).map r₁
  let f₀ := (L Z).map v.hom
  let E₀ := (A Z q).hom
  have hP : r₁' ≫ m = E₀ ≫ g :=
    analyticCartierLogComplementMap_comp_ordinary j' i' q hI' h'
  have hNat := (d f).homEquiv_naturality_left r₀' (b.hom ≫ m)
  have hComp : F₀.map r₀' ≫ (b.hom ≫ m) = (e₀ ≫ f₀ ≫ E₀) ≫ g := by
    change F₀.map r₀' ≫ (b.hom ≫ m) = _
    rw [← Category.assoc, hb]
    simp only [Category.assoc]
    exact congrArg (fun z => e₀ ≫ f₀ ≫ z) hP
  exact hNat.symm.trans ((congrArg ((d f).homEquiv _ _) hComp).trans
    (((d f).homEquiv_naturality_right (e₀ ≫ f₀ ≫ E₀) g).trans
      (congrArg (· ≫ (J f).map g) hAdj)))

set_option maxHeartbeats 3800000 in
include ha in
theorem analyticCartierOpenChart_complement :
    analyticCartierLogComplementMap j i q hI h ≫
        (J j).map (holomorphicExteriorToPushforward u q) ≫
        (analyticHolomorphicModulePushforwardCompIso u j).hom.app (Ω W q) ≫
        (analyticPushforwardCongr hcomm).hom.app (Ω W q) =
      (d f).homEquiv _ _ ((analyticCartierOpenChartIso f i i' q hI hI' a).hom ≫
        analyticCartierLogComplementMap j' i' q hI' h') ≫
        (analyticHolomorphicModulePushforwardCompIso j' f).hom.app (Ω W q) := by
  let r₀ := r i q hI
  let T := t j' f
  let : IsOpenImmersion T.left := inferInstanceAs (IsOpenImmersion (j'.left ≫ f.left))
  have hT : ∀ x : D, i x ∉ T.left.opensRange := by
    intro x hx
    apply h x
    obtain ⟨z,hz⟩ := hx
    have he : (u ≫ j).left z = i x := congrArg (fun k : W ⟶ Y => k.left z) hcomm |>.trans hz
    exact ⟨u.left z,he⟩
  let : IsIso ((Scheme.Modules.restrictFunctor T.left).map r₀) :=
    regularToCartierLogModule_restrict_isIso Y i T.left q hI hT
  apply analyticModuleMapToOpen_ext_of_precomp T r₀
  have hRight := analyticCartierOpenChart_adjunct_comp_regular j' f i i' q hI hI' h' a ha
  have hLeft : (L Y).map r₀ ≫ analyticCartierLogComplementMap j i q hI h =
      (A Y q).hom ≫ holomorphicExteriorToPushforward j q :=
    analyticCartierLogComplementMap_comp_ordinary j i q hI h
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hLeft, ← Category.assoc, hRight]
  simp only [Category.assoc, ← holomorphicExteriorToPushforward_comp,
    holomorphicExteriorToPushforward_congr hcomm]

#print axioms analyticCartierOpenChart_complement

abbrev analyticHolomorphicPushforwardEq {p p' : W ⟶ Y} (h : p = p') : J p ≅ J p' :=
  analyticPushforwardCongr h

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
