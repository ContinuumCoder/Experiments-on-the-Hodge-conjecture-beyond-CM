import MumfordUpstream.CubicWitnessRegularLogBoundary
import MumfordUpstream.CubicWitnessRegularLogCharts
import MumfordUpstream.CartierPolePullback
import MumfordUpstream.CartierLogNormalizedOpenRestriction

/-! The compact logarithmic coefficient modules restrict to the actual
logarithmic modules of the original regular pair. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Comparison.Betti TopologicalSpace

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000

private abbrev Cartier {X Z : Scheme.{0}} (i : Z ⟶ X) :=
  Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i
private abbrev I {X Z : Scheme.{0}} (i : Z ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule i
private abbrev Y := witnessRegularAmbientOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev G := i.ker

theorem witnessOriginalRegularLogBoundary_cartier : Cartier G.subschemeι := by
  intro x
  obtain ⟨U,hx,t,ht,hU⟩ := witnessRegularDivisorInclusion_cartier x
  refine ⟨U,hx,t,ht,?_⟩
  rwa [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_apply]

abbrev witnessOriginalRegularLogBoundary_invertible : Invertible.Scheme.Modules.IsInvertible (I G.subschemeι) :=
  cartierIdealModule_isInvertible G.subschemeι witnessOriginalRegularLogBoundary_cartier

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hJ : Cartier (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD))

private abbrev X : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev L := witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD
private abbrev a := witnessRegularAmbientToModification h₀ h₁ hA hdet D hD

local instance compactModificationRegularLog_smooth : Smooth (X h₀ h₁ hA hdet D hD).hom :=
  witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
local instance compactModificationRegularLog_etale : Etale (a h₀ h₁ hA hdet D hD).left :=
  inferInstanceAs (Etale (witnessCompactModification h₀ h₁ hA hdet D hD).outsideInclusion)

private theorem affineCartier_subscheme_iff {Z : Scheme.{0}} (C : Z.IdealSheafData)
    (h : ∀ x : Z, ∃ U : Z.affineOpens, x ∈ U.1 ∧
      ∃ t : Γ(Z,U.1), IsRegular t ∧ C.ideal U = Ideal.span {t}) : Cartier C.subschemeι := by
  intro x
  obtain ⟨U,hx,t,ht,hU⟩ := h x
  refine ⟨U,hx,t,ht,?_⟩
  rwa [← Scheme.Hom.ker_apply,Scheme.IdealSheafData.ker_subschemeι]

include hJ in
theorem witnessCompactCrossingLogBoundary_cartier : Cartier (L h₀ h₁ hA hdet D hD).subschemeι := by
  apply affineCartier_subscheme_iff
  intro x
  obtain ⟨U,hx,g,t,hg,ht,_,_,hT⟩ := witnessCompactCrossingIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD hJ x
  exact ⟨U,hx,g*t,hg.mul ht,hT⟩

private abbrev invT := witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD hJ
private abbrev compactLog (q : ℕ) : (X h₀ h₁ hA hdet D hD).left.Modules :=
  cartierLogModule (X h₀ h₁ hA hdet D hD) (L h₀ h₁ hA hdet D hD).subschemeι q
    (invT h₀ h₁ hA hdet D hD hJ)
private abbrev regularLog (q : ℕ) : Y.left.Modules :=
  cartierLogModule Y G.subschemeι q witnessOriginalRegularLogBoundary_invertible

include hJ in
private theorem witnessRegularLogBasis :
    Opens.IsBasis (Set.range (fun U : CartierLogOpenAffineChart
      (C := L h₀ h₁ hA hdet D hD) (D := G) (a h₀ h₁ hA hdet D hD) => U.key.1)) :=
  CartierLogOpenAffineChart.isBasis_of_comap (a h₀ h₁ hA hdet D hD)
    (witnessCrossing_comap_regularAmbient h₀ h₁ hA hdet D hD).symm (by
      intro x
      obtain ⟨U,hx,g,t,hg,ht,_,_,hT⟩ := witnessCompactCrossingIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD hJ x
      exact ⟨U,hx,g*t,hg.mul ht,hT⟩)

include hJ in
theorem witnessRegularLogRestrictionBasis :
    Opens.IsBasis (Set.range (fun U : CartierLogOpenAffineChart
      (C := L h₀ h₁ hA hdet D hD) (D := G) (a h₀ h₁ hA hdet D hD) => U.key.1)) :=
  witnessRegularLogBasis h₀ h₁ hA hdet D hD hJ

/-- Restricting the compact crossing log term to the regular ambient
deletes the exceptional component and retains the original cubic divisor. -/
def witnessCompactLogRestrictedToRegular (q : ℕ) :
    (Scheme.Modules.restrictFunctor (a h₀ h₁ hA hdet D hD).left).obj
      (compactLog h₀ h₁ hA hdet D hD hJ q) ≅ regularLog q :=
  cartierLogNormalizedOpenRestrictionIso (a h₀ h₁ hA hdet D hD)
    (invT h₀ h₁ hA hdet D hD hJ) witnessOriginalRegularLogBoundary_invertible
    (witnessRegularLogBasis h₀ h₁ hA hdet D hD hJ) q

theorem witnessCompactLogRestrictedToRegular_comp_regular (q : ℕ) :
    (Scheme.Modules.restrictFunctor (a h₀ h₁ hA hdet D hD).left).map
        (regularToCartierLogModule (X h₀ h₁ hA hdet D hD) (L h₀ h₁ hA hdet D hD).subschemeι q
          (invT h₀ h₁ hA hdet D hD hJ)) ≫
      (witnessCompactLogRestrictedToRegular h₀ h₁ hA hdet D hD hJ q).hom =
    (Exterior.OpenSheaf.exteriorOpenSheafIso (a h₀ h₁ hA hdet D hD) q).hom ≫
      regularToCartierLogModule Y G.subschemeι q witnessOriginalRegularLogBoundary_invertible :=
  cartierLogNormalizedOpenRestrictionIso_comp_regular (a h₀ h₁ hA hdet D hD)
    (invT h₀ h₁ hA hdet D hD hJ) witnessOriginalRegularLogBoundary_invertible
    (witnessRegularLogBasis h₀ h₁ hA hdet D hD hJ) q

#print axioms witnessOriginalRegularLogBoundary_cartier
#print axioms witnessCompactLogRestrictedToRegular
#print axioms witnessCompactLogRestrictedToRegular_comp_regular

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
