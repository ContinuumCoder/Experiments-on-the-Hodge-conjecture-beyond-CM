import MumfordUpstream.CubicWitnessRegularLogComplement
import MumfordUpstream.CubicWitnessLogToRegularAnalyticTerms
import MumfordUpstream.AnalyticCartierLogCochain
import MumfordUpstream.AlgebraicExteriorOpenPushforward
import MumfordUpstream.CartierRegularNumeratorComparison

/-! The two actual additive coefficient maps before extending to
integer cochains represent the same exterior form on the original open. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5300000
set_option maxRecDepth 15000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev B := AddCommGrpCat.{0}
private abbrev Z := witnessRegularAmbientOver
private abbrev U := witnessOriginalComplementOver
private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev j := witnessOriginalComplementInRegular
private abbrev k := witnessRegularAmbientToModification h₀ h₁ hA hdet D hD
private abbrev p := witnessRegularComplementIntoModification h₀ h₁ hA hdet D hD
private abbrev f := witnessOriginalFullToCompactZariski h₀ h₁ hA hdet D hD
private abbrev a := witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD
private abbrev G := witnessRegularDivisorInclusion.left.ker
private abbrev T := witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD
private abbrev hJ := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev hT := witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD
  (hJ h₀ h₁ hA hdet D hD hForm)
private abbrev hI := witnessOriginalRegularLogBoundary_invertible

local instance witnessRegularLogAnalyticCoefficient_open :
    IsOpenImmersion (p h₀ h₁ hA hdet D hD).left :=
  inferInstanceAs (IsOpenImmersion (j.left ≫ (k h₀ h₁ hA hdet D hD).left))
local instance witnessRegularLogAnalyticCoefficient_nonempty : Nonempty Z.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance witnessRegularLogAnalyticCoefficient_compactIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance witnessRegularLogAnalyticCoefficient_regularIntegral : IsIntegral Z.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private abbrev P {S W : TopCat.{0}} (f : S ⟶ W) := TopCat.Sheaf.pushforward B f
private abbrev F := SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf
private abbrev Ω (q : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf U q
private abbrev E (q : ℕ) := ModuleForget.holomorphicModuleSheafForgetIso
  (RegularSmoothness.NativeModel U) (schemeComplexPoints U) q
private abbrev h (q : ℕ) :=
  analyticCartierLogOrdinaryTermMap j G.subschemeι hI witnessOriginalRegularLog_disjoint q
private abbrev M (q : ℕ) := cartierLogModule (Y h₀ h₁ hA hdet D hD)
  (T h₀ h₁ hA hdet D hD).subschemeι q (hT h₀ h₁ hA hdet D hD hForm)

private abbrev α (q : ℕ) := witnessCompactLogToRegularAnalyticTerm h₀ h₁ hA hdet D hD
  (hJ h₀ h₁ hA hdet D hD hForm) q

private abbrev β (q : ℕ) :=
  cartierLogAlgebraicComplementMap (p h₀ h₁ hA hdet D hD) (T h₀ h₁ hA hdet D hD).subschemeι q
    (hT h₀ h₁ hA hdet D hD hForm) (witnessCrossingIdeal_disjoint_regularComplement h₀ h₁ hA hdet D hD)

theorem witnessCompactLog_regularAnalyticCoefficient (q : ℕ) :
    α h₀ h₁ hA hdet D hD hForm q ≫ (P (a h₀ h₁ hA hdet D hD)).map (h q) =
      (F h₀ h₁ hA hdet D hD).map (β h₀ h₁ hA hdet D hD hForm q ≫
        (Scheme.Modules.pushforward (p h₀ h₁ hA hdet D hD).left).map
          (witnessOriginalComplementAnalyticFormUnit q)) ≫
        (P (f h₀ h₁ hA hdet D hD)).map (E q).hom := by
  let hEq := witnessCompactLog_regularComplementAnalytic h₀ h₁ hA hdet D hD hForm q
  let i₀ := (p h₀ h₁ hA hdet D hD).left
  let F₀ := F h₀ h₁ hA hdet D hD
  let Z₀ := (Y h₀ h₁ hA hdet D hD).left
  let t := f h₀ h₁ hA hdet D hD
  let a₀ := a h₀ h₁ hA hdet D hD
  let h₀' := congrArg F₀.map hEq
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext O
  apply ConcreteCategory.hom_ext
  intro x
  have hx := congrArg (fun m => m.hom.app O x) h₀'
  let e₀ := (E q).hom.hom.app (op ((Opens.map t).obj O.unop))
  exact congrArg e₀ hx

private abbrev ordinaryToLog (q : ℕ) :=
  cartierRegularNumeratorInclusion (Z := Y h₀ h₁ hA hdet D hD)
    (I := T h₀ h₁ hA hdet D hD) (hT h₀ h₁ hA hdet D hD hForm)
    (witnessCompactCrossingLogBasis h₀ h₁ hA hdet D hD hForm) q

def witnessRegularOriginalFullAnalyticCoefficient (q : ℕ) :=
  (F h₀ h₁ hA hdet D hD).map
    (exteriorModuleSheafToPushforward (p h₀ h₁ hA hdet D hD) q ≫
      (Scheme.Modules.pushforward (p h₀ h₁ hA hdet D hD).left).map
        (witnessOriginalComplementAnalyticFormUnit q)) ≫
    (P (f h₀ h₁ hA hdet D hD)).map (E q).hom

private theorem comp_forget_regular {A C : Type*} [Category A] [Category C] (F₀ : A ⥤ C)
    {U L M N : A} {W V : C} {r : U ⟶ L} {b : L ⟶ M} {g : U ⟶ M} {u : M ⟶ N}
    {α : F₀.obj L ⟶ W} {s : W ⟶ V} {v : F₀.obj N ⟶ V}
    (hα : α ≫ s = F₀.map (b ≫ u) ≫ v) (hr : r ≫ b = g) :
    F₀.map r ≫ α ≫ s = F₀.map (g ≫ u) ≫ v := by
  rw [hα,← F₀.map_comp_assoc,← Category.assoc r b u,hr]

set_option linter.defProp false in
def witnessRegular_comp_regularAnalyticCoefficient (q : ℕ) :=
  let j₀ := p h₀ h₁ hA hdet D hD
  let L := (T h₀ h₁ hA hdet D hD).subschemeι
  let b := β h₀ h₁ hA hdet D hD hForm q
  let x := ordinaryToLog h₀ h₁ hA hdet D hD hForm q
  let he := cartierRegularNumeratorInclusion_eq_intrinsic (Z := Y h₀ h₁ hA hdet D hD)
    (I := T h₀ h₁ hA hdet D hD)
    (hT h₀ h₁ hA hdet D hD hForm) (witnessCompactCrossingLogBasis h₀ h₁ hA hdet D hD hForm) q
  let hv := (cartierLogAlgebraicComplementMap_comp_regular j₀ L q (hT h₀ h₁ hA hdet D hD hForm)
    (witnessCrossingIdeal_disjoint_regularComplement h₀ h₁ hA hdet D hD)).trans
    (exteriorModuleSheafToPushforward_eq_openAdjunct j₀ q)
  comp_forget_regular (F h₀ h₁ hA hdet D hD) (r := x) (b := b)
    (witnessCompactLog_regularAnalyticCoefficient h₀ h₁ hA hdet D hD hForm q)
    ((congrArg (· ≫ b) he).trans hv)

#print axioms witnessCompactLog_regularAnalyticCoefficient
#print axioms witnessRegular_comp_regularAnalyticCoefficient

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
