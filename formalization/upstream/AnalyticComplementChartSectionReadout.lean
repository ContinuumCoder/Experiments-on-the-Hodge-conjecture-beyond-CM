import MumfordUpstream.AnalyticComplementChartCoreFast

/-! Reading the ordinary holomorphic complement map on an analytic chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.AnalyticOpenModuleRestriction
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable {Y V Z W : Over complexBase}
  [IsIntegral Y.left] [Smooth Y.hom] [IsIntegral V.left] [Smooth V.hom]
  [IsIntegral Z.left] [Smooth Z.hom] [IsIntegral W.left] [Smooth W.hom]
  (j : V ⟶ Y) (j' : W ⟶ Z) (f : Z ⟶ Y) (u : W ⟶ V)
  [IsOpenImmersion j.left] [IsOpenImmersion j'.left] [IsOpenImmersion f.left]
  [IsOpenImmersion u.left] (hcomm : u ≫ j = j' ≫ f)

local instance analyticComplementChartSectionCompOpen {T₁ T₂ T₃ : Over complexBase}
    (a : T₁ ⟶ T₂) (b : T₂ ⟶ T₃) [IsOpenImmersion a.left] [IsOpenImmersion b.left] :
    IsOpenImmersion (a ≫ b).left := inferInstanceAs (IsOpenImmersion (a.left ≫ b.left))

private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  RegularSmoothness.NativeModel X
private abbrev J {A B : Over complexBase} [IsIntegral A.left] [Smooth A.hom] [IsIntegral B.left] [Smooth B.hom]
    (a : A ⟶ B) := ModulePushforwardSquare.analyticHolomorphicModulePushforward a
private abbrev Ω (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (n : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf X n
private abbrev readout {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
    (B : Opens (schemeComplexPoints X)) (n : ℕ) :=
  (SheafSections.holomorphicSheafSectionIso (E X) (schemeComplexPoints X) B n).hom

theorem analyticComplementChartOrdinarySectionMap_readout
    (B : Opens (schemeComplexPoints Z)) (n : ℕ)
    (a : ((J j).obj (Ω V n)).val.obj (op ((openImageFunctor f).obj B))) :
    let U := (openImageFunctor f).obj B
    let v := (analyticCartierChartComparisonRaw j j' f u hcomm n).val.app (op U) a
    analyticComplementChartOrdinarySectionMap j j' f u hcomm B n (readout (preimageOpen j U) n a) =
      readout (preimageOpen j' B) n
        (((J j').obj (Ω W n)).val.map (eqToHom (congrArg op (preimage_openImage f B))) v) := by
  intro U v
  let k := ((analyticComplementChartOrdinaryPullback j j' f u hcomm).f n).hom.app (op U)
  let t := (analyticComplementImageSections j' f B n).hom
  have hk : k (readout (preimageOpen j U) n a) = readout (preimageOpen (j' ≫ f) U) n v :=
    analyticComplementChartOrdinaryPullback_readout j j' f u hcomm U n a
  change t (k (readout (preimageOpen j U) n a)) = _
  erw [hk]
  exact analyticComplementImageSections_readout j' f B n v

#print axioms analyticComplementChartOrdinarySectionMap_readout

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
