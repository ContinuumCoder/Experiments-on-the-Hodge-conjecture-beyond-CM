import MumfordUpstream.CubicWitnessOriginalDoublePoleCentreReadout
import MumfordUpstream.AmbientOpenSectionFrame

/-! The value at a marked point of an original ambient global section
is computed by the restricted top-open coefficient. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open CubicAlgebraicAmbient Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AmbientOpenSectionFrame

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessOriginalDoublePoleModule
private abbrev π := (witnessCompactModification h₀ h₁ hA hdet D hD).toBase
private abbrev L := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev Cartier {X Z : Scheme.{0}} (i : Z ⟶ X) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i

variable (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
  κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
  witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)

private abbrev K := (Scheme.Modules.pushforward (π h₀ h₁ hA hdet D hD)).obj (L h₀ h₁ hA hdet D hD)

private def globalSectionPushforward (s : Γ(L h₀ h₁ hA hdet D hD,⊤)) : Γ(K h₀ h₁ hA hdet D hD,⊤) :=
  let h : π h₀ h₁ hA hdet D hD ⁻¹ᵁ (⊤ : cubicAmbientScheme.Opens) = ⊤ := by simp
  (L h₀ h₁ hA hdet D hD).val.map (eqToHom h).op s

include hForm in
theorem witnessRelaxedFiveGlobalToOriginal_readout_zero (hJ : Cartier (J h₀ h₁ hA hdet D hD)) (k : Fin 2)
    (V : cubicAmbientScheme.Opens) (hV : IsAffineOpen V) (p : Spec (.of ℂ) ⟶ V.toScheme)
    (hp : p ≫ V.ι = witnessOriginalCentrePoint k)
    (f : Γ(M,V) →ₗ[Γ(cubicAmbientScheme,V)] Γ(cubicAmbientScheme,V))
    (s : Γ(L h₀ h₁ hA hdet D hD,⊤)) :
    p.appTop (V.topIso.inv (f (M.val.map (homOfLE le_top).op
      (witnessRelaxedFiveGlobalToOriginal h₀ h₁ hA hdet D hD hJ s)))) = 0 := by
  let K₀ := K h₀ h₁ hA hdet D hD
  let t : Γ(K₀,⊤) := globalSectionPushforward h₀ h₁ hA hdet D hD s
  let g : K₀ ⟶ M := witnessRelaxedFivePushforwardToOriginal h₀ h₁ hA hdet D hD hJ
  let F := openSectionFrame M V f
  let z := topSectionToRestricted (K h₀ h₁ hA hdet D hD) V t
  have h := witnessRelaxedFivePushforwardToOriginal_readout_zero h₀ h₁ hA hdet D hD hForm hJ k V hV p hp F z
  have hg : ((Scheme.Modules.restrictFunctor V.ι).map g).app ⊤ z = topSectionToRestricted M V (g.app ⊤ t) :=
    topSectionToRestricted_natural (X := cubicAmbientScheme) (M := K₀) (N := M) g V t
  have hd : F (topSectionToRestricted M V (g.app ⊤ t)) =
      V.topIso.inv (f (M.val.map (homOfLE le_top).op (g.app ⊤ t))) := openSectionFrame_of_global M V f (g.app ⊤ t)
  have he := congrArg p.appTop (congrArg F hg |>.trans hd)
  exact he.symm.trans h

#print axioms witnessRelaxedFiveGlobalToOriginal_readout_zero

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
