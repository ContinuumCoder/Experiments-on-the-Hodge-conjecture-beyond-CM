import MumfordUpstream.CubicWitnessNativeCompactLogLift
import MumfordUpstream.CubicWitnessRegularAnalyticResidueComponents
import MumfordUpstream.CubicWitnessRegularResidueNativeStructure
import MumfordUpstream.CubicWitnessNativeResidueRightCoefficient

/-! Read the retained degrees of the compact logarithmic realization
followed by the signed analytic residue. -/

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
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

private abbrev B := AddCommGrpCat.{0}
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev X := witnessRegularAmbientOver
private abbrev Y := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev j := witnessOriginalComplementInRegular
private abbrev I := i.ker
private abbrev hI := witnessOriginalRegularLogBoundary_invertible
private abbrev hD := witnessOriginalRegularLog_disjoint
private abbrev P {A C : TopCat.{0}} (f : A ⟶ C) := TopCat.Sheaf.pushforward B f
local instance leftCoefficientPushAdd {A C : TopCat.{0}} (f : A ⟶ C) : (P f).Additive := ⟨by intros; rfl⟩
local instance leftCoefficientPushZero {A C : TopCat.{0}} (f : A ⟶ C) : (P f).PreservesZeroMorphisms :=
  ⟨by intros; rfl⟩
local instance leftCoefficientAmbientNonempty : Nonempty X.left := Nonempty.map i (inferInstance : Nonempty Y.left)
local instance leftCoefficientCompactIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance leftCoefficientAmbientIntegral : IsIntegral X.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance leftCoefficientMono (q : ℕ) : Mono (analyticCartierLogOrdinaryTermMap j I.subschemeι hI hD q) :=
  witnessRegularAnalyticLogOrdinary_mono q

private abbrev hd := witnessRegularAnalyticLogDifferential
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

private theorem readResidueTerm {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {S W : D} {A B X U V : C} (i : S ⟶ S) (p : S ⟶ W) (ω : W ⟶ F.obj A) (x : A ⟶ B)
    (r : B ⟶ X) (s : X ⟶ U) (t : U ⟶ V) (z : A ⟶ V)
    (hi : i = 𝟙 S) (h : x ≫ r ≫ s ≫ t = z) :
    ((i ≫ p ≫ ω ≫ F.map x) ≫ F.map r) ≫ F.map s ≫ F.map t = p ≫ ω ≫ F.map z := by
  simp only [Category.assoc,hi,Category.id_comp]
  rw [← F.map_comp,← F.map_comp,← F.map_comp,h]

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hHom : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev F := P (witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hHom)
private abbrev hCart := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hHom hForm
private abbrev ω (q : ℕ) := witnessCompactLogToRegularAnalyticTerm h₀ h₁ hA hdet D hHom
  (hCart h₀ h₁ hA hdet D hHom hForm) (q+1)
private abbrev Y' : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hHom)
private abbrev T := witnessCompactCrossingIdeal h₀ h₁ hA hdet D hHom
private abbrev hC := witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hHom
  (hCart h₀ h₁ hA hdet D hHom hForm)
private abbrev hB := witnessCompactCrossingLogBasis h₀ h₁ hA hdet D hHom hForm
private abbrev d := cartierLogDifferentialOnBasis (Z := Y' h₀ h₁ hA hdet D hHom)
  (I := T h₀ h₁ hA hdet D hHom) (hC h₀ h₁ hA hdet D hHom hForm) 4 (hB h₀ h₁ hA hdet D hHom hForm)
private abbrev ε (k : ℤ) := (eqToHom
  (witnessCompactResidueTwoTermSequence_X₂ h₀ h₁ hA hdet D hHom hForm)).hom.f k

set_option linter.defProp false in
def witnessCompactResidueLeftCoefficient_four (h₃ : r 3 = witnessRegularAnalyticResidueNative 3) :=
  readResidueTerm (F h₀ h₁ hA hdet D hHom) (ε h₀ h₁ hA hdet D hHom hForm 4)
    (twoTermPreviousTermIso (d h₀ h₁ hA hdet D hHom hForm) 5).hom
    (ω h₀ h₁ hA hdet D hHom hForm 3) (e 3) ((ρ r hr₀ hr har).hom.f 4) (s 3) (t 3)
    (witnessRegularAnalyticResidueNative 3)
    (witnessCompactResiduePlacementTwo_id h₀ h₁ hA hdet D hHom hForm 4)
    ((witnessRegularAnalyticResidueComponent_read r hr₀ hr har 3).trans h₃)

set_option linter.defProp false in
def witnessCompactResidueLeftCoefficient_five (h₄ : r 4 = witnessRegularAnalyticResidueNative 4) :=
  readResidueTerm (F h₀ h₁ hA hdet D hHom) (ε h₀ h₁ hA hdet D hHom hForm 5)
    (twoTermLastTermIso (d h₀ h₁ hA hdet D hHom hForm) 5).hom
    (ω h₀ h₁ hA hdet D hHom hForm 4) (e 4) ((ρ r hr₀ hr har).hom.f 5) (s 4) (t 4)
    (witnessRegularAnalyticResidueNative 4)
    (witnessCompactResiduePlacementTwo_id h₀ h₁ hA hdet D hHom hForm 5)
    ((witnessRegularAnalyticResidueComponent_read r hr₀ hr har 4).trans h₄)

#print axioms witnessCompactResidueLeftCoefficient_four
#print axioms witnessCompactResidueLeftCoefficient_five

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
