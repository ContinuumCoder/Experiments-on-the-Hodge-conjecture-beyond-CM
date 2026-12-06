import MumfordUpstream.CubicWitnessNativeCompactLogLift
import MumfordUpstream.CubicWitnessNativeResidueLeftCoefficient
import MumfordUpstream.CubicWitnessNativeCompactLogResidueGlobal

/-! The actual compact logarithmic lift gives the same signed residue
after analytification on the regular pair. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel MumfordUpstream.AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.PositiveCochainDerivedDirectImage MumfordUpstream.TwoTermResidueSequence
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

private abbrev B := AddCommGrpCat.{0}
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev X := witnessRegularAmbientOver
private abbrev Y := witnessOriginalRegularOver
private abbrev W := schemeComplexPointsFunctor.obj X
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev j := witnessOriginalComplementInRegular
private abbrev I := i.ker
private abbrev hI := witnessOriginalRegularLogBoundary_invertible
private abbrev disjoint := witnessOriginalRegularLog_disjoint
private abbrev hD := witnessRegularLogBoundary_disjoint
private abbrev P {A C : TopCat.{0}} (f : A ⟶ C) := TopCat.Sheaf.pushforward B f
local instance sameResiduePushAdd {A C : TopCat.{0}} (f : A ⟶ C) : (P f).Additive :=
  ⟨by intros; rfl⟩
local instance sameResiduePushZero {A C : TopCat.{0}} (f : A ⟶ C) : (P f).PreservesZeroMorphisms :=
  ⟨by intros; rfl⟩
local instance sameResidueNonempty : Nonempty X.left := Nonempty.map i (inferInstance : Nonempty Y.left)
local instance sameResidueCompactIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance sameResidueAmbientIntegral : IsIntegral X.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance sameResidueMono (q : ℕ) : Mono (analyticCartierLogOrdinaryTermMap j I.subschemeι hI hD q) :=
  witnessRegularAnalyticLogOrdinary_mono q
local instance sameResidueMono' (q : ℕ) : Mono (analyticCartierLogOrdinaryTermMap j I.subschemeι hI disjoint q) :=
  witnessRegularAnalyticLogOrdinary_mono q

private abbrev hd := witnessRegularAnalyticLogDifferential
private abbrev O := analyticOrdinaryHolomorphicCochains X
private abbrev L := witnessRegularAnalyticLogCochains hd
private abbrev K := witnessRegularAnalyticClosedCochains
private abbrev a := witnessRegularAnalyticOrdinaryLogInclusion hd
private abbrev K' := positiveComplex K

variable (r : ∀ q : ℕ, L.X (q+1) ⟶ K.X q)
  (hr₀ : L.d 0 1 ≫ r 0 = 0)
  (hr : ∀ q, L.d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-K.d q (q+1)))
  (har : ∀ q, a.f (q+1) ≫ r q = 0)

private abbrev ρ := (witnessRegularAnalyticResidueSequence hd r hr₀ hr har).g
private abbrev s (q : ℕ) := (plusCochainShiftComponentIso K' (-1) ((q+1 : ℕ) : ℤ)).hom
private abbrev t (q : ℕ) := (SignedResidueCochainSequence.positiveShiftedResidueSourceRead K q).hom
private abbrev e (q : ℕ) := (L.extendXIso E (show E.f (q+1) = ((q+1 : ℕ) : ℤ) by simp [E])).inv

private abbrev equalityRight {T : Type*} {s t : T} (_ : s = t) := t

private theorem readOfEquality {C : Type*} [Category C] {A D E F : C}
    (f g : A ⟶ D) (v : D ⟶ E) (w : E ⟶ F) [Mono v] [Mono w]
    {r t : A ⟶ F} (hf : f ≫ v ≫ w = r) (hg : g ≫ v ≫ w = t) (h : r = t) : f = g :=
  (cancel_mono (v ≫ w)).mp (hf.trans (h.trans hg.symm))


variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hHom : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev f := witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hHom
private abbrev P₀ := P (f h₀ h₁ hA hdet D hHom)
local instance nativeResidueSquarePushforwardAdditive : (P₀ h₀ h₁ hA hdet D hHom).Additive :=
  sameResiduePushAdd _
local instance nativeResidueSquarePushforwardZero : (P₀ h₀ h₁ hA hdet D hHom).PreservesZeroMorphisms :=
  sameResiduePushZero _
private abbrev R := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hHom hForm
private abbrev α := witnessCompactLogToNativeRegularAnalytic h₀ h₁ hA hdet D hHom hForm
private abbrev τ := witnessCompactClosedRegularAnalyticRestriction h₀ h₁ hA hdet D hHom hForm
private abbrev hL₄ (h₃ : r 3 = witnessRegularAnalyticResidueNative 3) :=
  witnessCompactResidueLeftCoefficient_four r hr₀ hr har h₀ h₁ hA hdet D hHom hForm h₃
private abbrev hL₅ (h₄ : r 4 = witnessRegularAnalyticResidueNative 4) :=
  witnessCompactResidueLeftCoefficient_five r hr₀ hr har h₀ h₁ hA hdet D hHom hForm h₄
private abbrev hR₄ := witnessCompactResidueRightCoefficient_four h₀ h₁ hA hdet D hHom hForm
private abbrev hR₅ := witnessCompactResidueRightCoefficient_five h₀ h₁ hA hdet D hHom hForm

private theorem sameResidue_four
    (hrₙ : r 3 = witnessRegularAnalyticResidueNative 3)
    (hCoeff : equalityRight (hL₄ r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hrₙ) =
      equalityRight (hR₄ h₀ h₁ hA hdet D hHom hForm)) :
    witnessCompactLogFourToRegularAnalytic hd h₀ h₁ hA hdet D hHom hForm ≫
      (P₀ h₀ h₁ hA hdet D hHom).map ((ρ r hr₀ hr har).hom.f 4) =
    ((R h₀ h₁ hA hdet D hHom hForm).g ≫ τ h₀ h₁ hA hdet D hHom hForm).hom.f 4 := by
  let F := P₀ h₀ h₁ hA hdet D hHom
  let s₀ := s 3
  let t₀ := t 3
  letI : IsIso (F.map s₀) := F.map_isIso _
  letI : IsIso (F.map t₀) := F.map_isIso _
  exact readOfEquality _ _ (F.map s₀) (F.map t₀)
    (hL₄ r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hrₙ)
    (hR₄ h₀ h₁ hA hdet D hHom hForm) hCoeff

private theorem sameResidue_five
    (hrₙ : r 4 = witnessRegularAnalyticResidueNative 4)
    (hCoeff : equalityRight (hL₅ r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hrₙ) =
      equalityRight (hR₅ h₀ h₁ hA hdet D hHom hForm)) :
    witnessCompactLogFiveToRegularAnalytic hd h₀ h₁ hA hdet D hHom hForm ≫
      (P₀ h₀ h₁ hA hdet D hHom).map ((ρ r hr₀ hr har).hom.f 5) =
    ((R h₀ h₁ hA hdet D hHom hForm).g ≫ τ h₀ h₁ hA hdet D hHom hForm).hom.f 5 := by
  let F := P₀ h₀ h₁ hA hdet D hHom
  let s₀ := s 4
  let t₀ := t 4
  letI : IsIso (F.map s₀) := F.map_isIso _
  letI : IsIso (F.map t₀) := F.map_isIso _
  exact readOfEquality _ _ (F.map s₀) (F.map t₀)
    (hL₅ r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hrₙ)
    (hR₅ h₀ h₁ hA hdet D hHom hForm) hCoeff

theorem witnessCompactNativeResidueSquare_of_coefficients
    (hr₃ : r 3 = witnessRegularAnalyticResidueNative 3)
    (hr₄ : r 4 = witnessRegularAnalyticResidueNative 4)
    (hc₃ : equalityRight (hL₄ r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hr₃) =
      equalityRight (hR₄ h₀ h₁ hA hdet D hHom hForm))
    (hc₄ : equalityRight (hL₅ r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hr₄) =
      equalityRight (hR₅ h₀ h₁ hA hdet D hHom hForm)) :
    α h₀ h₁ hA hdet D hHom hForm ≫
      (P₀ h₀ h₁ hA hdet D hHom).mapCochainComplexPlus.map (ρ r hr₀ hr har) =
    (R h₀ h₁ hA hdet D hHom hForm).g ≫ τ h₀ h₁ hA hdet D hHom hForm :=
  witnessCompactLogRegularAnalyticLiftOriginal_residueComp hd h₀ h₁ hA hdet D hHom hForm _ _
    (sameResidue_four r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hr₃ hc₃)
    (sameResidue_five r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hr₄ hc₄)

set_option linter.defProp false in
def witnessCompactNativeResidueBetti_of_coefficients
    (hr₃ : r 3 = witnessRegularAnalyticResidueNative 3)
    (hr₄ : r 4 = witnessRegularAnalyticResidueNative 4)
    (hc₃ : equalityRight (hL₄ r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hr₃) =
      equalityRight (hR₄ h₀ h₁ hA hdet D hHom hForm))
    (hc₄ : equalityRight (hL₅ r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hr₄) =
      equalityRight (hR₅ h₀ h₁ hA hdet D hHom hForm)) :=
  witnessCompactRegularNativeLogHypercohomology_residue h₀ h₁ hA hdet D hHom hForm
    (α h₀ h₁ hA hdet D hHom hForm) (ρ r hr₀ hr har)
    (witnessCompactNativeResidueSquare_of_coefficients r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hr₃ hr₄ hc₃ hc₄)

#print axioms witnessCompactNativeResidueSquare_of_coefficients
#print axioms witnessCompactNativeResidueBetti_of_coefficients

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

