import MumfordUpstream.CubicWitnessRegularResidueChartTransport
import MumfordUpstream.CubicWitnessStrictRegularLogComplement
import MumfordUpstream.CubicWitnessRegularResidueBasis
import MumfordUpstream.CubicWitnessResidueSheafSequence
import MumfordUpstream.CartierResidueOpenSheafComparison
import MumfordUpstream.CubicWitnessRegularLogCoefficients

/-! The compact residue morphism restricts to the genuine Cartier
residue of the original regular cubic pair. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicFormsModel MumfordUpstream.AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6400000
set_option maxRecDepth 16000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev X := witnessRegularAmbientOver
private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev f := witnessRegularAmbientToModification h₀ h₁ hA hdet D hD
private abbrev u := (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD).left
private abbrev i := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev j := witnessRegularDivisorInclusion.left
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev F : X.left.IdealSheafData := ⊤
private abbrev H := witnessOriginalRegularDivisorSquare h₀ h₁ hA hdet D hD
private abbrev T := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev hE := witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD (T h₀ h₁ hA hdet D hD hForm)
private abbrev B := witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD
private abbrev A := witnessStrictBoundary_disjoint_originalRegular h₀ h₁ hA hdet D hD

local instance compactResidueOpenClosed : IsClosedImmersion (i h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
local instance compactResidueOpenSmooth : Smooth (Y h₀ h₁ hA hdet D hD).hom :=
  witnessModificationStructure_smooth h₀ h₁ hA hdet D hD

include hForm in
private theorem regularResidueCommonCharts (W : X.left.Opens) (x : witnessOriginalRegularOver.left)
    (hx : j x ∈ W) :
    ∃ U : CommonResidueChart (f h₀ h₁ hA hdet D hD) (i h₀ h₁ hA hdet D hD) (E h₀ h₁ hA hdet D hD),
      j x ∈ U.U.1 ∧ U.U.1 ≤ W := by
  obtain ⟨U,hxU,hUW,ι,fi,li,c,hg,ht,hu⟩ := witnessRegularResidueChart_fromCompact
    h₀ h₁ hA hdet D hD hForm (witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm) W x hx
  exact ⟨⟨U,ι,fi,li,c,hg,ht,hu⟩,hxU,hUW⟩

private theorem totalIdealEquality :
    j.ker * F = (witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD).comap (f h₀ h₁ hA hdet D hD).left :=
  (Scheme.IdealSheafData.mul_top _).trans (witnessCrossing_comap_regularAmbient h₀ h₁ hA hdet D hD).symm

include hForm in
private theorem regularResidueCommonBasis :
    Opens.IsBasis (Set.range (fun U : CartierLogOpenAffineChart
      (C := witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD) (D := j.ker * F)
      (f h₀ h₁ hA hdet D hD) => U.key.1)) := by
  apply CartierLogOpenAffineChart.isBasis_of_comap _
    (totalIdealEquality h₀ h₁ hA hdet D hD)
  intro x
  obtain ⟨U,hU,g,t,hg,ht,_,_,hT⟩ := witnessCompactCrossingIdeal_locallyRegularPrincipal
    h₀ h₁ hA hdet D hD (T h₀ h₁ hA hdet D hD hForm) x
  exact ⟨U,hU,g*t,hg.mul ht,hT⟩

def witnessCompactLogRestrictedToRegularResidue (q : ℕ) :=
  cartierLogNormalizedOpenRestrictionIso (f h₀ h₁ hA hdet D hD)
    (hE h₀ h₁ hA hdet D hD hForm) witnessRegularResidueTotal_isInvertible
    (regularResidueCommonBasis h₀ h₁ hA hdet D hD hForm) q

def witnessRegularAlgebraicResidueMap (q : ℕ) :=
  cartierResidueSheafMap witnessRegularResidueTotal_isInvertible witnessRegularResidueBoundary_isInvertible
    q witnessRegularCartierResidueBasis

def witnessCompactRegularResidueSquare (q : ℕ) :=
  cartierResidueOpen_sheaf (f h₀ h₁ hA hdet D hD) (i h₀ h₁ hA hdet D hD) j
    (u h₀ h₁ hA hdet D hD) (H h₀ h₁ hA hdet D hD) (E h₀ h₁ hA hdet D hD)
    (B h₀ h₁ hA hdet D hD) witnessRegularResidueBoundary_isInvertible
    (hE h₀ h₁ hA hdet D hD hForm) witnessRegularResidueTotal_isInvertible
    (totalIdealEquality h₀ h₁ hA hdet D hD) (witnessStrict_comap_regularAmbient h₀ h₁ hA hdet D hD).symm
    (regularResidueCommonBasis h₀ h₁ hA hdet D hD hForm)
    (witnessResidueBasis h₀ h₁ hA hdet D hD hForm) witnessRegularCartierResidueBasis
    (A h₀ h₁ hA hdet D hD) q (regularResidueCommonCharts h₀ h₁ hA hdet D hD hForm)

#print axioms witnessCompactRegularResidueSquare

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
