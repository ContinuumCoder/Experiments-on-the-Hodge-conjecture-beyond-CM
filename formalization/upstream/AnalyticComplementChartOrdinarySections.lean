import MumfordUpstream.AnalyticOpenComplementChart
import MumfordUpstream.AnalyticOpenHolomorphicPullback
import MumfordUpstream.AnalyticComplementImageSections

/-! Taking ordinary holomorphic forms on the chart of an open
complement commutes with exterior differentiation and is injective. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.AnalyticOpenModuleRestriction
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev T (Z : Over complexBase) := schemeComplexPointsFunctor.obj Z
private abbrev R (Z : Over complexBase) := (T Z).Sheaf AddCommGrpCat.{0}

variable {Y V Z W : Over complexBase}
  [IsIntegral Y.left] [Smooth Y.hom] [IsIntegral V.left] [Smooth V.hom]
  [IsIntegral Z.left] [Smooth Z.hom] [IsIntegral W.left] [Smooth W.hom]
  (j : V ⟶ Y) (j' : W ⟶ Z) (f : Z ⟶ Y) (u : W ⟶ V)
  [IsOpenImmersion j.left] [IsOpenImmersion j'.left] [IsOpenImmersion f.left]
  [IsOpenImmersion u.left] (hcomm : u ≫ j = j' ≫ f)

local instance ordinaryChartOpenComposition {T₁ T₂ T₃ : Over complexBase} (a : T₁ ⟶ T₂) (b : T₂ ⟶ T₃)
    [IsOpenImmersion a.left] [IsOpenImmersion b.left] : IsOpenImmersion (a ≫ b).left :=
  inferInstanceAs (IsOpenImmersion (a.left ≫ b.left))

private abbrev K {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] (p : X ⟶ Y) [IsOpenImmersion p.left] :=
  analyticOpenHolomorphicCochains p
private abbrev S {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] (p : X ⟶ Y) [IsOpenImmersion p.left]
    (B : Opens (T Y)) (n : ℕ) := ((K p).X n).presheaf.obj (op B)
private abbrev B₀ (B : Opens (T Z)) := (openImageFunctor f).obj B

def analyticOrdinaryCochainsCongr {p q : W ⟶ Y} [IsOpenImmersion p.left] [IsOpenImmersion q.left]
    (e : p = q) : K p ≅ K q := by
  subst q
  exact Iso.refl _

def analyticComplementChartOrdinaryPullback : K j ⟶ K (j' ≫ f) :=
  analyticOpenHolomorphicPullback u j ≫ (analyticOrdinaryCochainsCongr hcomm).hom

def analyticComplementChartOrdinarySectionMap (B : Opens (T Z)) (n : ℕ) :
    S j (B₀ f B) n → S j' B n :=
  fun s => (analyticComplementImageSections j' f B n).hom
    (((analyticComplementChartOrdinaryPullback j j' f u hcomm).f n).hom.app (op (B₀ f B)) s)

theorem analyticComplementChartOrdinarySectionMap_d (B : Opens (T Z))
    (n : ℕ) (s : S j (B₀ f B) n) :
    analyticComplementChartOrdinarySectionMap j j' f u hcomm B (n+1)
        (((K j).d n (n+1)).hom.app (op (B₀ f B)) s) =
      ((K j').d n (n+1)).hom.app (op B)
        (analyticComplementChartOrdinarySectionMap j j' f u hcomm B n s) := by
  let r := analyticComplementChartOrdinaryPullback j j' f u hcomm
  let U := B₀ f B
  have e := ConcreteCategory.congr_hom
    (congrArg (fun v => v.hom.app (op U)) (r.comm n (n+1))) s
  exact (congrArg (analyticComplementImageSections j' f B (n+1)).hom e.symm).trans
    (analyticComplementImageSections_d j' f B n ((r.f n).hom.app (op U) s))

private theorem pullback_injective_on_image (A : Opens (T Y))
    (hA : (preimageOpen j A : Set (schemeComplexPoints V)) ⊆
      Set.range (schemeComplexPoints.map u)) (n : ℕ) :
    Function.Injective (((analyticOpenHolomorphicPullback u j).f n).hom.app (op A)) := by
  let s₀ := SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel V)
    (schemeComplexPoints V) (preimageOpen j A) n
  let s₁ := SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel W)
    (schemeComplexPoints W) (preimageOpen (u ≫ j) A) n
  have hm := holomorphicExteriorToPushforward_apply_injective u (preimageOpen j A) hA n
  change Function.Injective (fun v : DeRhamComplex.forms (RegularSmoothness.NativeModel V)
    (preimageOpen j A) n =>
      (analyticOpenHolomorphicPullbackRawTerm u j n).hom.app (op A) v) at hm
  intro a b e
  obtain ⟨v,rfl⟩ := (ConcreteCategory.bijective_of_isIso s₀.hom).2 a
  obtain ⟨w,rfl⟩ := (ConcreteCategory.bijective_of_isIso s₀.hom).2 b
  apply congrArg (fun x => s₀.hom x)
  apply hm
  apply (ConcreteCategory.bijective_of_isIso s₁.hom).1
  exact (analyticOpenHolomorphicPullback_term_apply u j A n v).symm.trans
    (e.trans (analyticOpenHolomorphicPullback_term_apply u j A n w))

theorem analyticComplementChartOrdinarySectionMap_injective
    (hRange : Set.range j'.left = f.left ⁻¹' Set.range j.left)
    (B : Opens (T Z)) (n : ℕ) :
    Function.Injective (analyticComplementChartOrdinarySectionMap j j' f u hcomm B n) := by
  let U := B₀ f B
  have hU : (preimageOpen j U : Set (schemeComplexPoints V)) ⊆ Set.range (schemeComplexPoints.map u) := by
    intro x hx
    have hr := MumfordUpstream.AnalyticOpenComplementChart.analyticOpenComplementChart_image
      j j' f u hcomm hRange B
    change x ∈ (Opens.map (schemeComplexPointsFunctor.map j)).obj U at hx
    rw [← hr] at hx
    obtain ⟨w,_,hw⟩ := hx
    exact ⟨w,hw⟩
  let e := analyticOrdinaryCochainsCongr hcomm
  let A := AddCommGrpCat.{0}
  let G := (HomologicalComplex.eval (R Y) (.up ℕ) n) ⋙
    TopCat.Sheaf.forget A (T Y) ⋙ (evaluation (Opens (T Y))ᵒᵖ A).obj (op U)
  have H : Function.Injective ((e.hom.f n).hom.app (op U)) := by
    change Function.Injective (G.map e.hom)
    exact (ConcreteCategory.bijective_of_isIso (G.map e.hom)).1
  exact (ConcreteCategory.bijective_of_isIso (analyticComplementImageSections j' f B n).hom).1.comp
    (H.comp (pullback_injective_on_image j u U hU n))

#print axioms analyticComplementChartOrdinarySectionMap_d
#print axioms analyticComplementChartOrdinarySectionMap_injective

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
