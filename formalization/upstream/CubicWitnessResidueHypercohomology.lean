import MumfordUpstream.CubicWitnessResidueSheafSequence
import MumfordUpstream.CartierResidueCochain
import MumfordUpstream.CubicWitnessLogDifferentials
import MumfordUpstream.CubicWitnessExceptionalLogVanishing

/-! Compact residue in degree five on the actual Newton modification
of the cubic witness. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicExteriorModuleSheaf CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev I := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev X : Over complexBase := Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev T := witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD
private abbrev B := witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD
private abbrev J := Opens.grothendieckTopology (Y h₀ h₁ hA hdet D hD).left
private abbrev Ab := AddCommGrpCat.{0}
private abbrev Sh := Sheaf (J h₀ h₁ hA hdet D hD) Ab
private abbrev Γ₀ : Sh h₀ h₁ hA hdet D hD ⥤ Ab := Sheaf.Γ (J h₀ h₁ hA hdet D hD) Ab

local instance compactResidueStrictClosed : IsClosedImmersion (I h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

local instance : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} (Sh h₀ h₁ hA hdet D hD) := HasDerivedCategory.standard _
local instance : HasFiniteBiproducts (Sh h₀ h₁ hA hdet D hD) := Abelian.hasFiniteBiproducts
local instance : (Γ₀ h₀ h₁ hA hdet D hD).Additive :=
  (constantSheafΓAdj (J h₀ h₁ hA hdet D hD) Ab).right_adjoint_additive

private abbrev hJ := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm

private theorem excBasis : Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart
    (Y h₀ h₁ hA hdet D hD) (E h₀ h₁ hA hdet D hD) => U.U.1)) := by
  let : Smooth (Y h₀ h₁ hA hdet D hD).hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  exact affineLogDifferentialChart_isBasis _ _
    (witnessCompactExceptionalIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD)

include hForm in
private theorem crossingBasis : Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart
    (Y h₀ h₁ hA hdet D hD) (T h₀ h₁ hA hdet D hD) => U.U.1)) := by
  let : Smooth (Y h₀ h₁ hA hdet D hD).hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  apply affineLogDifferentialChart_isBasis
  intro x
  obtain ⟨U,hU,g,t,hg,ht,_,_,hP⟩ := witnessCompactCrossingIdeal_locallyRegularPrincipal
    h₀ h₁ hA hdet D hD (hJ h₀ h₁ hA hdet D hD hForm) x
  exact ⟨U,hU,g*t,hg.mul ht,hP⟩

include hForm in
private theorem strictBasis : Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart
    (X h₀ h₁ hA hdet D hD) (B h₀ h₁ hA hdet D hD) => U.U.1)) := by
  let : Smooth (X h₀ h₁ hA hdet D hD).hom := witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm
  exact affineLogDifferentialChart_isBasis _ _
    (witnessStrictBoundaryIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD)

/-- Degree four and degree five upstairs, and degree three and degree
four on the strict divisor, shifted to degree four and degree five. -/
def witnessCompactResidueTwoTermSequence : ShortComplex (CochainComplex.Plus (Sh h₀ h₁ hA hdet D hD)) :=
  cartierResidueTwoTermSequence
    (witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD (hJ h₀ h₁ hA hdet D hD hForm))
    (witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD) 3
    (witnessResidueBasis h₀ h₁ hA hdet D hD hForm)
    (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD)
    (witnessAdditionalBasis h₀ h₁ hA hdet D hD (hJ h₀ h₁ hA hdet D hD hForm))
    (excBasis h₀ h₁ hA hdet D hD) (crossingBasis h₀ h₁ hA hdet D hD hForm)
    (strictBasis h₀ h₁ hA hdet D hD hForm) 5

theorem witnessCompactResidueTwoTermSequence_shortExact :
    ((witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).map (CochainComplex.Plus.ι _)).ShortExact :=
  cartierResidueTwoTermSequence_shortExact _ _ _ _ _ _ _ _ _ _

abbrev witnessStrictExceptionalLogBasis := strictBasis h₀ h₁ hA hdet D hD hForm

abbrev witnessCompactCrossingLogBasis := crossingBasis h₀ h₁ hA hdet D hD hForm

theorem witnessCompactResidueTwoTermSequence_X₂ :
    (witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).X₂ =
      Mumford.TwoTermHypercohomology.twoTerm
        (cartierLogDifferentialOnBasis (Z := Y h₀ h₁ hA hdet D hD) (I := T h₀ h₁ hA hdet D hD)
          (witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD (hJ h₀ h₁ hA hdet D hD hForm)) 4
          (witnessCompactCrossingLogBasis h₀ h₁ hA hdet D hD hForm)) 5 := rfl

def witnessStrictResidueDifferential :=
  cartierLogDifferentialOnBasis (Z := X h₀ h₁ hA hdet D hD) (I := B h₀ h₁ hA hdet D hD)
    (witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD) 3
    (witnessStrictExceptionalLogBasis h₀ h₁ hA hdet D hD hForm)

theorem witnessCompactResidueTwoTermSequence_X₃ :
    (witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).X₃ =
      Mumford.TwoTermHypercohomology.twoTerm
        (-((TopCat.Sheaf.pushforward Ab (I h₀ h₁ hA hdet D hD).base).map
          (witnessStrictResidueDifferential h₀ h₁ hA hdet D hD hForm))) 5 :=
  cartierResidueTwoTermSequence_X₃ _ _ _ _ _ _ _ _ _ _

theorem witnessCompactResidue_hypercohomology5_epi :
    Epi ((DerivedCategory.Plus.homologyFunctor Ab 5).map
      ((Γ₀ h₀ h₁ hA hdet D hD).rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q).map
        (witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).g))) := by
  let S := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm
  let d := witnessCompactExceptionalLogDifferential h₀ h₁ hA hdet D hD 4
  exact witnessCompactExceptionalLog_hypercohomology5_residue_epi h₀ h₁ hA hdet D hD d
    S.f S.g S.zero (witnessCompactResidueTwoTermSequence_shortExact h₀ h₁ hA hdet D hD hForm)

#print axioms witnessCompactResidueTwoTermSequence_shortExact
#print axioms witnessCompactResidue_hypercohomology5_epi

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
