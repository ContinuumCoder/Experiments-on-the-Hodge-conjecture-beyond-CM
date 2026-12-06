import MumfordUpstream.CartierStrictRelaxedRegularCompatibility
import MumfordUpstream.CubicWitnessCompactLogToRelaxed
import MumfordUpstream.CubicWitnessRelaxedComplementRestriction

/-! On the actual common complement, the degree-five strict and
relaxed cochain coefficients realize to the same ordinary form. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev i := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev G := (i h₀ h₁ hA hdet D hD).ker
private abbrev V := witnessModificationComplementOpen h₀ h₁ hA hdet D hD
private abbrev hE := witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD
private abbrev hI := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev hT := witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD
  (hI h₀ h₁ hA hdet D hD hForm)

local instance witnessStrictRelaxedComplementClosed : IsClosedImmersion (i h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

private abbrev hB := CartierResidueChart.relaxed_isBasis
  (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD) (E := E h₀ h₁ hA hdet D hD)
  (witnessResidueBasis h₀ h₁ hA hdet D hD hForm)
private abbrev j := cartierComplementInclusion (Y h₀ h₁ hA hdet D hD) (V h₀ h₁ hA hdet D hD)

private theorem productIdeal_disjoint_open {X : Scheme.{0}} (G₀ E₀ : X.IdealSheafData) (V₀ : X.Opens)
    (hG : ∀ x : G₀.subscheme, G₀.subschemeι x ∉ V₀)
    (hE₀ : ∀ x : E₀.subscheme, E₀.subschemeι x ∉ V₀) (x : (G₀ * E₀).subscheme) :
    (G₀ * E₀).subschemeι x ∉ V₀.ι.opensRange := by
  let z := (G₀ * E₀).subschemeι x
  have hz : z ∈ ((G₀ * E₀).support : Set X) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x,rfl⟩
  rw [Scheme.IdealSheafData.support_mul] at hz
  intro h
  change z ∈ V₀.ι.opensRange at h
  rw [Scheme.Opens.opensRange_ι] at h
  rcases (show z ∈ (G₀.support : Set X) ∨ z ∈ (E₀.support : Set X) from hz) with hz | hz
  · rw [← Scheme.IdealSheafData.range_subschemeι] at hz
    obtain ⟨x',hx'⟩ := hz
    exact hG x' (hx'.symm ▸ h)
  · rw [← Scheme.IdealSheafData.range_subschemeι] at hz
    obtain ⟨x',hx'⟩ := hz
    exact hE₀ x' (hx'.symm ▸ h)

theorem witnessCrossingIdeal_disjoint_commonComplement (x : (G h₀ h₁ hA hdet D hD * E h₀ h₁ hA hdet D hD).subscheme) :
    (G h₀ h₁ hA hdet D hD * E h₀ h₁ hA hdet D hD).subschemeι x ∉
      (j h₀ h₁ hA hdet D hD).left.opensRange :=
  productIdeal_disjoint_open (G h₀ h₁ hA hdet D hD) (E h₀ h₁ hA hdet D hD) (V h₀ h₁ hA hdet D hD)
    (witnessStrictIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)
    (witnessExceptionalIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD) x

include hForm in
private theorem witnessStrictKernel_isInvertible :
    OAI.AlgebraicGeometry.SheafCohomology.Projective.Invertible.Scheme.Modules.IsInvertible
      (SchemeIdealModule.BundleCycles.schemeIdealModule (G h₀ h₁ hA hdet D hD).subschemeι) := by
  apply cartierIdealModule_isInvertible
  intro x
  obtain ⟨U,hx,t,ht,hU⟩ := hI h₀ h₁ hA hdet D hD hForm x
  refine ⟨U,hx,t,ht,?_⟩
  rwa [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_apply]

theorem witnessStrictToRelaxedFive_commonOpen_comp_ordinary :
    (Scheme.Modules.restrictFunctor (V h₀ h₁ hA hdet D hD).ι).map
      (strictLogToRelaxedFive (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD)
        (E := E h₀ h₁ hA hdet D hD) (hE h₀ h₁ hA hdet D hD)
        (hT h₀ h₁ hA hdet D hD hForm) (hB h₀ h₁ hA hdet D hD hForm)) ≫
      (witnessRelaxedFiveComplementIso h₀ h₁ hA hdet D hD (hI h₀ h₁ hA hdet D hD hForm)).hom =
    (cartierLogComplementIso (j h₀ h₁ hA hdet D hD)
      (G h₀ h₁ hA hdet D hD * E h₀ h₁ hA hdet D hD).subschemeι 5
      (hT h₀ h₁ hA hdet D hD hForm) (witnessCrossingIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)).hom := by
  let a := Scheme.Modules.restrictAdjunction (V h₀ h₁ hA hdet D hD).ι
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_naturality_left]
  exact strictlyRelaxedFive_comp_complement (Z := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD)
    (E := E h₀ h₁ hA hdet D hD) (hE h₀ h₁ hA hdet D hD)
    (witnessStrictKernel_isInvertible h₀ h₁ hA hdet D hD hForm)
    (hT h₀ h₁ hA hdet D hD hForm) (hB h₀ h₁ hA hdet D hD hForm) (V h₀ h₁ hA hdet D hD)
    (witnessExceptionalIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)
    (witnessStrictIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)
    (witnessCrossingIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)

#print axioms witnessStrictToRelaxedFive_commonOpen_comp_ordinary

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
