import MumfordUpstream.CubicWitnessGlobalLogForms
import MumfordUpstream.CubicWitnessStrictCartier

/-! The intrinsic logarithmic module for the sum of the reduced
exceptional divisor and the strict cubic on the compact witness. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD

local instance : IsClosedImmersion (J h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

/-- The product of ideals defines the sum of the two actual divisors. -/
def witnessCompactCrossingIdeal : (M h₀ h₁ hA hdet D hD).globalModel.IdealSheafData :=
  (J h₀ h₁ hA hdet D hD).ker * E h₀ h₁ hA hdet D hD

theorem witnessCompactCrossingIdeal_locallyRegularPrincipal
    (hJ : Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (J h₀ h₁ hA hdet D hD))
    (x : (M h₀ h₁ hA hdet D hD).globalModel) :
    let X := (M h₀ h₁ hA hdet D hD).globalModel
    let I := (J h₀ h₁ hA hdet D hD).ker
    let T := E h₀ h₁ hA hdet D hD
    ∃ W : X.affineOpens, x ∈ W.1 ∧ ∃ g t : Γ(X, W.1), IsRegular g ∧ IsRegular t ∧
      I.ideal W = Ideal.span {g} ∧ T.ideal W = Ideal.span {t} ∧
      (witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD).ideal W = Ideal.span {g * t} := by
  obtain ⟨U,hU,g,hg,hI⟩ := hJ x
  obtain ⟨V,hV,t,ht,hT⟩ := witnessCompactExceptionalIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD x
  have hL : (J h₀ h₁ hA hdet D hD).ker.ideal U = Ideal.span {g} :=
    (Scheme.Hom.ker_apply (J h₀ h₁ hA hdet D hD) U).trans hI
  exact regularPrincipalIdeal_mul _ _ x hU hV g t hg ht hL hT

theorem witnessCompactCrossingHasRegularPrincipalImageIdeals
    (hJ : Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (J h₀ h₁ hA hdet D hD)) :
    Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals
      (witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD).subschemeι := by
  intro x
  let I := witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD
  obtain ⟨W,hW,g,t,hg,ht,_,_,hP⟩ := witnessCompactCrossingIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD hJ x
  refine ⟨W,hW,g*t,hg.mul ht,?_⟩
  change RingHom.ker (I.subschemeι.app W.1).hom = Ideal.span {g*t}
  rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]
  exact hP

theorem witnessCompactCrossingIdeal_isInvertible
    (hJ : Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (J h₀ h₁ hA hdet D hD)) :
    Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule
      (witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD).subschemeι) := by
  classical
  let X := (M h₀ h₁ hA hdet D hD).globalModel
  let L := Cartier.IdealBundle.Cycles.cartierIdealLineBundle _
    (witnessCompactCrossingHasRegularPrincipalImageIdeals h₀ h₁ hA hdet D hD hJ)
  choose U hU frame using L.locallyTrivial
  refine ⟨X,U,top_unique (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hU x⟩),?_⟩
  intro x
  exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (U x).ι).symm.app L.sheaf) ≪≫ Classical.choice (frame x)⟩

/-- Exterior forms with logarithmic poles along the strict and
exceptional divisors on the compact modified ambient scheme. -/
def witnessCompactCrossingLogForms
    (hJ : Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (J h₀ h₁ hA hdet D hD)) (q : ℕ) :
    (M h₀ h₁ hA hdet D hD).globalModel.Modules :=
  cartierLogModule (Over.mk ((M h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex))
    (witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD).subschemeι q
    (witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD hJ)

#print axioms witnessCompactCrossingIdeal_locallyRegularPrincipal
#print axioms witnessCompactCrossingIdeal_isInvertible
#print axioms witnessCompactCrossingLogForms

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
