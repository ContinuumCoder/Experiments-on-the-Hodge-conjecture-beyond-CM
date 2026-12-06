import MumfordUpstream.AnalyticCartierChartSectionComparison
import MumfordUpstream.AnalyticComplementChartOrdinarySections
import MumfordUpstream.AnalyticOpenAdjointSections
import MumfordUpstream.AnalyticComplementImageReadout

/-! The comparison of charts on the ordinary holomorphic complex,
including the inherited exterior differential. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.AnalyticOpenModuleRestriction
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 8600000
set_option maxRecDepth 12000

variable {Y V Z W : Over complexBase}
  [IsIntegral Y.left] [Smooth Y.hom] [IsIntegral V.left] [Smooth V.hom]
  [IsIntegral Z.left] [Smooth Z.hom] [IsIntegral W.left] [Smooth W.hom]
  (j : V ⟶ Y) (j' : W ⟶ Z) (f : Z ⟶ Y) (u : W ⟶ V)
  [IsOpenImmersion j.left] [IsOpenImmersion j'.left] [IsOpenImmersion f.left]
  [IsOpenImmersion u.left] (hcomm : u ≫ j = j' ≫ f)

local instance compOpen {T₁ T₂ T₃ : Over complexBase} (a : T₁ ⟶ T₂) (b : T₂ ⟶ T₃)
    [IsOpenImmersion a.left] [IsOpenImmersion b.left] : IsOpenImmersion (a ≫ b).left :=
  inferInstanceAs (IsOpenImmersion (a.left ≫ b.left))

private abbrev TS (X : Over complexBase) := schemeComplexPointsFunctor.obj X
private abbrev B₀ (B : Opens (TS Z)) := (openImageFunctor f).obj B
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  RegularSmoothness.NativeModel X
private abbrev J {A B : Over complexBase} [IsIntegral A.left] [Smooth A.hom] [IsIntegral B.left] [Smooth B.hom]
    (a : A ⟶ B) := ModulePushforwardSquare.analyticHolomorphicModulePushforward a
private abbrev Ω (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (n : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf X n
private abbrev readout {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
    (B : Opens (schemeComplexPoints X)) (n : ℕ) :=
  (SheafSections.holomorphicSheafSectionIso (E X) (schemeComplexPoints X) B n).hom

private theorem congr_readout {p q : W ⟶ Y} [IsOpenImmersion p.left] [IsOpenImmersion q.left]
    (h : p = q) (A : Opens (schemeComplexPoints Y)) (n : ℕ)
    (a : ((J p).obj (Ω W n)).val.obj (op A)) :
    (((analyticOrdinaryCochainsCongr h).hom.f n).hom.app (op A)) (readout (preimageOpen p A) n a) =
      readout (preimageOpen q A) n
        (((analyticHolomorphicPushforwardEq h).hom.app (Ω W n)).val.app (op A) a) := by
  subst q
  rfl

theorem analyticComplementChartOrdinaryPullback_readout
    (U : Opens (TS Y)) (n : ℕ) (a : ((J j).obj (Ω V n)).val.obj (op U)) :
    ((analyticComplementChartOrdinaryPullback j j' f u hcomm).f n).hom.app (op U)
      (readout (preimageOpen j U) n a) =
    readout (preimageOpen (j' ≫ f) U) n
      ((analyticCartierChartComparisonRaw j j' f u hcomm n).val.app (op U) a) := by
  let k := (analyticOpenHolomorphicPullback u j).f n
  let t := (analyticOrdinaryCochainsCongr hcomm).hom.f n
  let p := (analyticOpenHolomorphicPullbackRawTerm u j n).hom.app (op U)
  let l := (analyticHolomorphicPushforwardEq hcomm).hom.app (Ω W n)
  change t.hom.app (op U) (k.hom.app (op U) (readout (preimageOpen j U) n a)) = _
  let c := (J j).map (holomorphicExteriorToPushforward u n) ≫
    (analyticHolomorphicModulePushforwardCompIso u j).hom.app (Ω W n)
  have hc : (analyticCartierChartComparisonRaw j j' f u hcomm n).val.app (op U) a =
      l.val.app (op U) (p a) := by
    change _ = l.val.app (op U) (c.val.app (op U) a)
    have he : analyticCartierChartComparisonRaw j j' f u hcomm n = c ≫ l :=
      (Category.assoc _ _ _).symm
    rw [he]
    rfl
  have h₀ := analyticOpenHolomorphicPullback_term_apply u j U n a
  have h₁ := congr_readout hcomm U n (p a)
  change t.hom.app (op U) (k.hom.app (op U) (readout (preimageOpen j U) n a)) = _
  erw [h₀,h₁,← hc]

#print axioms analyticComplementChartOrdinaryPullback_readout
end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
