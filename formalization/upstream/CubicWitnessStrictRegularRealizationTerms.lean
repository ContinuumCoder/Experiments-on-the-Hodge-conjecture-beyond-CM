import MumfordUpstream.CubicWitnessStrictLogRegularClass
import MumfordUpstream.CartierFilteredRetainedCompatibility

/-! Literal retained coefficients of the filtered comparison on the
strict transform, in the two degrees used for the residue. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicFormsModel MumfordUpstream.AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.TwoTermResidueSequence
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev X : Over complexBase := Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)
private abbrev I := witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD
private abbrev hI := witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD
private abbrev hB := witnessStrictExceptionalLogBasis h₀ h₁ hA hdet D hD hForm
private abbrev d := witnessStrictResidueDifferential h₀ h₁ hA hdet D hD hForm

set_option linter.defProp false in
def witnessStrictLogRetainedRead (q : ℕ) (hq : 3 ≤ q) :=
  cartierLogFilteredRetainedTermIso (Z := X h₀ h₁ hA hdet D hD) (I := I h₀ h₁ hA hdet D hD)
    (hI h₀ h₁ hA hdet D hD) (hB h₀ h₁ hA hdet D hD hForm) 3 q hq

set_option linter.defProp false in
def witnessStrictOrdinaryToLog_retained_read (q : ℕ) (hq : 3 ≤ q) :=
  let w := (witnessStrictLogRetainedRead h₀ h₁ hA hdet D hD hForm q hq).hom
  let A := cartierLogFromAlgebraicTruncation (Z := X h₀ h₁ hA hdet D hD) (I := I h₀ h₁ hA hdet D hD)
    (hI h₀ h₁ hA hdet D hD) (hB h₀ h₁ hA hdet D hD hForm) 3
  let h : (witnessStrictOrdinaryToLogPlus h₀ h₁ hA hdet D hD hForm).hom = A :=
    witnessStrictOrdinaryToLogPlus_hom h₀ h₁ hA hdet D hD hForm
  (congrArg (fun v => v.f (q : ℤ) ≫ w) h).trans <|
    cartierLogFromAlgebraicTruncation_retained_read (Z := X h₀ h₁ hA hdet D hD) (I := I h₀ h₁ hA hdet D hD)
      (hI h₀ h₁ hA hdet D hD) (hB h₀ h₁ hA hdet D hD hForm) 3 q hq

theorem witnessStrictLogFirstTwo_three :
    (witnessStrictLogFirstTwo h₀ h₁ hA hdet D hD hForm).hom.f 3 ≫
      (twoTermPreviousTermIso (d h₀ h₁ hA hdet D hD hForm) 4).hom =
    (witnessStrictLogRetainedRead h₀ h₁ hA hdet D hD hForm 3 le_rfl).hom := by
  have h := cartierLogFilteredFirstTwo_f_previous (Z := X h₀ h₁ hA hdet D hD) (I := I h₀ h₁ hA hdet D hD)
    (hI h₀ h₁ hA hdet D hD) (hB h₀ h₁ hA hdet D hD hForm) 3 4 (by decide)
  exact h.trans (Category.id_comp _)

theorem witnessStrictLogFirstTwo_four :
    (witnessStrictLogFirstTwo h₀ h₁ hA hdet D hD hForm).hom.f 4 ≫
      (twoTermLastTermIso (d h₀ h₁ hA hdet D hD hForm) 4).hom =
    (witnessStrictLogRetainedRead h₀ h₁ hA hdet D hD hForm 4 (by decide)).hom := by
  have h := cartierLogFilteredFirstTwo_f_last (Z := X h₀ h₁ hA hdet D hD) (I := I h₀ h₁ hA hdet D hD)
    (hI h₀ h₁ hA hdet D hD) (hB h₀ h₁ hA hdet D hD hForm) 3 4 (by decide)
  exact h.trans (Category.id_comp _)

#print axioms witnessStrictOrdinaryToLog_retained_read
#print axioms witnessStrictLogFirstTwo_three
#print axioms witnessStrictLogFirstTwo_four

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

