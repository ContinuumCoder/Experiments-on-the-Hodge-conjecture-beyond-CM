import MumfordUpstream.CubicWitnessActualCoefficientRegularShared
import MumfordUpstream.CubicWitnessRelaxedNativeAlgebraicCoefficient
import MumfordUpstream.OpenSheafDirectImageCancellation
import MumfordUpstream.ExteriorOpenModuleTopReadout

/-! The actual degree-five coefficient is the relaxed exterior form on
the common complement followed by ordinary analytification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open AdditiveHolomorphicBettiReadout OpenCochainDirectImageExtension
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev W := witnessModificationComplementOpen h₀ h₁ hA hdet D hD
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev Ab := AddCommGrpCat.{0}
private abbrev G := SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf
private abbrev p := witnessModificationComplementInclusion h₀ h₁ hA hdet D hD
private abbrev j := (p h₀ h₁ hA hdet D hD).left.base
private abbrev K := Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) ⊤
private abbrev T := TopCat.of (↥(K h₀ h₁ hA hdet D hD))
private abbrev F := RegularSmoothness.NativeModel (U h₀ h₁ hA hdet D hD)
private abbrev L := additiveHolomorphicPlus (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD)
private abbrev f := witnessCommonComplementToZariski h₀ h₁ hA hdet D hD
private abbrev P {X Z : TopCat.{0}} (u : X ⟶ Z) := TopCat.Sheaf.pushforward Ab u

private abbrev m := witnessRelaxedLastTermCoefficient h₀ h₁ hA hdet D hD hForm
  (witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm)
private abbrev r := (G h₀ h₁ hA hdet D hD).map (witnessRegularToRelaxedFive h₀ h₁ hA hdet D hD hForm)
private abbrev c := witnessOpenAnalyticTopToCompact h₀ h₁ hA hdet D hD
private abbrev m₁ := exteriorOpenModuleReadout (W h₀ h₁ hA hdet D hD).ι
    (N := exteriorModuleSheaf (U h₀ h₁ hA hdet D hD) 5)
    (witnessRelaxedFiveNativeAlgebraic h₀ h₁ hA hdet D hD hForm)
    (witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD 5)
    (c h₀ h₁ hA hdet D hD)

private abbrev sourceOf {C : Type*} [Category C] {X Y : C} (_ : X ⟶ Y) := X
private abbrev targetOf {C : Type*} [Category C] {X Y : C} (_ : X ⟶ Y) := Y

/-- The two proposed degree-five readouts agree when restricted along regular forms. -/
abbrev WitnessRelaxedDegreeFiveRegularReadout : Prop :=
  r h₀ h₁ hA hdet D hD hForm ≫ m h₀ h₁ hA hdet D hD hForm =
    r h₀ h₁ hA hdet D hD hForm ≫ m₁ h₀ h₁ hA hdet D hD hForm

theorem witnessRelaxedActualCoefficient_eq_open_of_regular
    (hh : WitnessRelaxedDegreeFiveRegularReadout h₀ h₁ hA hdet D hD hForm) :
    @Eq (sourceOf (m₁ h₀ h₁ hA hdet D hD hForm) ⟶ targetOf (m₁ h₀ h₁ hA hdet D hD hForm))
      (m h₀ h₁ hA hdet D hD hForm) (m₁ h₀ h₁ hA hdet D hD hForm) := by
  let Z := (Y h₀ h₁ hA hdet D hD).left.toTopCat
  let W₀ := W h₀ h₁ hA hdet D hD
  let U₀ := U h₀ h₁ hA hdet D hD
  let T₀ := T h₀ h₁ hA hdet D hD
  let g : T₀ ⟶ (Opens.toTopCat Z).obj W₀ :=
    TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩ ≫ Analytification.Base.analytificationMap U₀
  have hF : g ≫ W₀.inclusion' = f h₀ h₁ hA hdet D hD := Category.assoc _ _ _
  let r₀ := r h₀ h₁ hA hdet D hD hForm
  let m₀ := m h₀ h₁ hA hdet D hD hForm
  let m' := m₁ h₀ h₁ hA hdet D hD hForm
  have hr := witnessRegularToRelaxedFive_onOpen_isIso h₀ h₁ hA hdet D hD hForm
  let d := (L h₀ h₁ hA hdet D hD).obj.X 5
  let iso := (eqToIso (congrArg (fun u : T₀ ⟶ Z => P u) hF)).app d
  apply (cancel_mono iso.inv).mp
  apply sheafToOpenDirectImage_ext W₀ g r₀ hr
  exact (Category.assoc r₀ m₀ iso.inv).symm.trans
    ((congrArg (· ≫ iso.inv) hh).trans (Category.assoc r₀ m' iso.inv))

#print axioms witnessRelaxedActualCoefficient_eq_open_of_regular

theorem witnessRelaxedActualCoefficient_eq_open_from_actual
    (hh : WitnessRelaxedDegreeFiveRegularReadout h₀ h₁ hA hdet D hD hForm) :
    m h₀ h₁ hA hdet D hD hForm = m₁ h₀ h₁ hA hdet D hD hForm :=
  witnessRelaxedActualCoefficient_eq_open_of_regular h₀ h₁ hA hdet D hD hForm hh

#print axioms witnessRelaxedActualCoefficient_eq_open_from_actual

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
