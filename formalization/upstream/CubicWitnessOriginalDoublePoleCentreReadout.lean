import MumfordUpstream.CubicWitnessRelaxedTopCentreVanishing
import MumfordUpstream.AffineCoefficientPushforwardSections

/-! The ordinary double-pole section produced by the compact relaxed
term has zero numerator at each marked point. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicAmbient Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AffineFlatModuleCohomology
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.LineBundle.MorphismCoordinate.Cycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev π := (witnessCompactModification h₀ h₁ hA hdet D hD).toBase
private abbrev L := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev Cartier {X Z : Scheme.{0}} (c : Z ⟶ X) :=
  Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals c

variable (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
  κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
  witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)

include hForm in
/-- The canonical ordinary double-pole comparison has value zero
at the marked point in every local linear frame. -/
theorem witnessRelaxedFivePushforwardToOriginal_readout_zero
    (hJ : Cartier (J h₀ h₁ hA hdet D hD)) (j : Fin 2)
    (V : cubicAmbientScheme.Opens) (hV : IsAffineOpen V)
    (p : Spec (.of ℂ) ⟶ V.toScheme) (hp : p ≫ V.ι = witnessOriginalCentrePoint j)
    (frame : Γ(witnessOriginalDoublePoleModule.restrict V.ι,⊤) →ₗ[Γ(V.toScheme,⊤)] Γ(V.toScheme,⊤))
    (z : Γ(((Scheme.Modules.pushforward (π h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD)).restrict V.ι,⊤)) :
    let u := (Scheme.Modules.restrictFunctor V.ι).map
      (witnessRelaxedFivePushforwardToOriginal h₀ h₁ hA hdet D hD hJ)
    p.appTop (frame (u.app ⊤ z)) = 0 := by
  intro u
  let e := coefficientGlobalSectionsOpenPushforwardIso (π h₀ h₁ hA hdet D hD) (L h₀ h₁ hA hdet D hD) V
  let v := (frame.comp (moduleSectionLinearMap u ⊤)).comp e.toLinearMap
  have h := witnessRelaxedDoublePole_readout_zero_at_centre h₀ h₁ hA hdet D hD hForm j V hV p hp v (e.symm z)
  have hv : v (e.symm z) = frame (u.app ⊤ z) := by
    simp only [v,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] <;> rfl
  rwa [hv] at h

#print axioms witnessRelaxedFivePushforwardToOriginal_readout_zero

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
