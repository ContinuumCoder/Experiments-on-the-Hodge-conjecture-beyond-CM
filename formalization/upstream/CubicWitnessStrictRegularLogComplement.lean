import MumfordUpstream.CubicWitnessRegularResidueSquare
import MumfordUpstream.CubicWitnessStrictBoundaryLogForms
import MumfordUpstream.AnalyticCartierComplement

/-! The exceptional divisor of the compact strict transform is
disjoint from the original regular cubic, giving its native logarithmic
restriction to that open. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicFormsModel MumfordUpstream.AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev E := witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD
private abbrev i := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev j := witnessRegularDivisorInclusion.left
private abbrev k := (witnessRegularAmbientToModification h₀ h₁ hA hdet D hD).left
private abbrev u := (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD).left
private abbrev E₀ := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD

theorem witnessStrictBoundary_comap_originalRegular :
    (E h₀ h₁ hA hdet D hD).comap (u h₀ h₁ hA hdet D hD) = ⊤ := by
  change ((E₀ h₀ h₁ hA hdet D hD).comap (i h₀ h₁ hA hdet D hD)).comap
    (u h₀ h₁ hA hdet D hD) = ⊤
  rw [← Scheme.IdealSheafData.comap_comp, ← witnessOriginalRegularDivisorSquare,
    Scheme.IdealSheafData.comap_comp]
  have he : (E₀ h₀ h₁ hA hdet D hD).comap (k h₀ h₁ hA hdet D hD) = ⊤ :=
    witnessExceptional_comap_regularAmbient h₀ h₁ hA hdet D hD
  have he' := congrArg (fun J => Scheme.IdealSheafData.comap J j) he
  exact he'.trans (Scheme.IdealSheafData.comap_top j)

theorem witnessStrictBoundary_disjoint_originalRegular (x : (E h₀ h₁ hA hdet D hD).subscheme) :
    (E h₀ h₁ hA hdet D hD).subschemeι x ∉ (u h₀ h₁ hA hdet D hD).opensRange := by
  rintro ⟨y,hy⟩
  let F := E h₀ h₁ hA hdet D hD
  let v := u h₀ h₁ hA hdet D hD
  have hx : F.subschemeι x ∈ (F.support : Set _) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self x
  have hy' : y ∈ ((F.comap v).support : Set _) := by
    rw [Scheme.IdealSheafData.support_comap]
    have he : v y = F.subschemeι x := hy
    rw [← he] at hx
    exact hx
  rw [witnessStrictBoundary_comap_originalRegular h₀ h₁ hA hdet D hD,
    Scheme.IdealSheafData.support_top] at hy'
  exact hy'

#print axioms witnessStrictBoundary_comap_originalRegular
#print axioms witnessStrictBoundary_disjoint_originalRegular

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
