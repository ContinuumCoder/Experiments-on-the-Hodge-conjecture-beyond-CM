import MumfordUpstream.CartierResidueSheafSequence
import MumfordUpstream.CubicWitnessStrictResidueBasis
import MumfordUpstream.AffineCrossingSectionCoordinates
import MumfordUpstream.CubicWitnessStrictBoundaryLogForms

/-! Specialization of the global Cartier residue sequence to the compact
Newton modification of the fixed cubic. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev X := witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD
private abbrev I := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD

local instance compactStrictClosed : IsClosedImmersion (I h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

abbrev WitnessResidueNormalEquations : Prop :=
  ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
    κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
    witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G

theorem witnessStrictCartier_of_normalEquations (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D) :
    Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (I h₀ h₁ hA hdet D hD) := by
  intro x
  obtain ⟨U,hU,g,hg,hI⟩ := witnessStrictIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD hForm x
  refine ⟨U,hU,g,hg,?_⟩
  rwa [← Scheme.Hom.ker_apply]

theorem witnessStrictSmooth_of_normalEquations (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D) :
    Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD) := by
  apply smooth_of_closedPoint_smoothLocus
  intro w hw
  by_cases hc : ((w ≫ I h₀ h₁ hA hdet D hD) ≫ (witnessCompactModification h₀ h₁ hA hdet D hD).toBase)
      (IsLocalRing.closedPoint ℂ) ∈ witnessCompactPoints
  · obtain ⟨j,hj⟩ := hc
    obtain ⟨κ,δ,f,G,hκ,ht,hG,hN⟩ := hForm j
    exact witnessStrictSmoothLocus_at_center_point h₀ h₁ hA hdet D hD j κ δ f hκ ht G hG hN w hw hj.symm
  · exact witnessStrictSmoothLocus_off_centers h₀ h₁ hA hdet D hD w hw hc

theorem witnessAdditionalBasis (hJ : Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (I h₀ h₁ hA hdet D hD)) :
    Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart (Y h₀ h₁ hA hdet D hD) (E h₀ h₁ hA hdet D hD)
      (I h₀ h₁ hA hdet D hD).ker => U.U.1)) := by
  let : Smooth (Y h₀ h₁ hA hdet D hD).hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  apply additionalDivisorChart_isBasis
  intro x
  obtain ⟨U,hU,g,t,hg,ht,hG,hT,_⟩ := witnessCompactCrossingIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD hJ x
  exact ⟨U,hU,t,g,ht,hg,hT,hG⟩

theorem witnessResidueBasis (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D) :
    Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y h₀ h₁ hA hdet D hD)
      (i := I h₀ h₁ hA hdet D hD) (E := E h₀ h₁ hA hdet D hD))) := by
  apply cartierResidueChart_isBasis (witnessAdditionalBasis h₀ h₁ hA hdet D hD
    (witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm))
  intro W x hx
  let hS := witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm
  obtain ⟨A,_,ι,fi,li,z,j,hOpen,hxJ,hJW,hℂ,hG,hT,_⟩ :=
    witnessStrictZariskiResidue_in_open h₀ h₁ hA hdet D hD hForm hS W x hx
  let : IsOpenImmersion j := hOpen
  obtain ⟨U,hU,d,hdg,hdt,_⟩ := zariskiCrossing_in_sectionCoordinates (Y h₀ h₁ hA hdet D hD)
    (I h₀ h₁ hA hdet D hD).ker (E h₀ h₁ hA hdet D hD) z j hℂ hG hT
  use ⟨U,ι,fi,li,d,hdg,hdt⟩
  refine ⟨?_,?_⟩
  · change (I h₀ h₁ hA hdet D hD) x ∈ (U.1 : Set (Y h₀ h₁ hA hdet D hD).left)
    rwa [hU]
  · intro y hy
    exact hJW (hU ▸ hy)

variable (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

def witnessResidueSheafSequence (q : ℕ) : ShortComplex (Y h₀ h₁ hA hdet D hD).left.Modules :=
  let hJ := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
  cartierResidueSheafSequence (witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD hJ)
    (witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD) q
    (witnessResidueBasis h₀ h₁ hA hdet D hD hForm)
    (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD)
    (witnessAdditionalBasis h₀ h₁ hA hdet D hD hJ)

theorem witnessResidueSheafSequence_shortExact (q : ℕ) :
    (witnessResidueSheafSequence h₀ h₁ hA hdet D hD hForm q).ShortExact :=
  cartierResidueSheafSequence_shortExact _ _ _ _ _ _

#print axioms witnessResidueBasis
#print axioms witnessResidueSheafSequence_shortExact

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
