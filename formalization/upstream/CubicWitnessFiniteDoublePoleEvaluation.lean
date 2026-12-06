import MumfordUpstream.CubicWitnessOriginalDoublePoleCentreReadout

/-! Evaluation of the ordinary double-pole numerator on the original
five-coordinate affine chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicAmbient Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

abbrev witnessOriginalFiniteOpen : cubicAmbientScheme.Opens := witnessFiniteAffineEmbedding.opensRange

def witnessOriginalFiniteIso : ambientNewtonSpace ≅ witnessOriginalFiniteOpen.toScheme :=
  IsOpenImmersion.isoOfRangeEq witnessFiniteAffineEmbedding witnessOriginalFiniteOpen.ι (by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι])

theorem witnessOriginalFiniteOpen_isAffine : IsAffineOpen witnessOriginalFiniteOpen := by
  let : IsAffine ambientNewtonSpace := inferInstanceAs (IsAffine (Spec (CommRingCat.of NewtonAmbientRing)))
  exact IsAffine.of_isIso witnessOriginalFiniteIso.inv

def witnessOriginalFiniteNumerator : Γ(witnessOriginalFiniteOpen.toScheme,⊤) →+* NewtonAmbientRing :=
  (Scheme.ΓSpecIso (CommRingCat.of NewtonAmbientRing)).hom.hom.comp witnessOriginalFiniteIso.hom.appTop.hom

private def originalFiniteCentre (j : Fin 2) : Spec (.of ℂ) ⟶ witnessOriginalFiniteOpen.toScheme :=
  Spec.map (CommRingCat.ofHom (eval (actualFramedCenter (witnessRows ℂ) 8 j))) ≫ witnessOriginalFiniteIso.hom

private theorem originalFiniteCentre_comp (j : Fin 2) :
    originalFiniteCentre j ≫ witnessOriginalFiniteOpen.ι = witnessOriginalCentrePoint j := by
  rw [originalFiniteCentre, Category.assoc, witnessOriginalFiniteIso,
    IsOpenImmersion.isoOfRangeEq_hom_fac, witnessOriginalCentrePoint]

theorem witnessOriginalFiniteNumerator_eval (j : Fin 2) (r : Γ(witnessOriginalFiniteOpen.toScheme,⊤)) :
    eval (actualFramedCenter (witnessRows ℂ) 8 j) (witnessOriginalFiniteNumerator r) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((originalFiniteCentre j).appTop r) := by
  let f := CommRingCat.ofHom (eval (actualFramedCenter (witnessRows ℂ) 8 j))
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f) (witnessOriginalFiniteIso.hom.appTop r)
  rw [originalFiniteCentre, Scheme.Hom.comp_appTop]
  exact h.symm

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
theorem witnessRelaxedFivePushforwardToOriginal_finiteNumerator_vanishes
    (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (frame : Γ(witnessOriginalDoublePoleModule.restrict witnessOriginalFiniteOpen.ι,⊤)
      →ₗ[Γ(witnessOriginalFiniteOpen.toScheme,⊤)] Γ(witnessOriginalFiniteOpen.toScheme,⊤))
    (z : Γ(((Scheme.Modules.pushforward (π h₀ h₁ hA hdet D hD)).obj
      (L h₀ h₁ hA hdet D hD)).restrict witnessOriginalFiniteOpen.ι,⊤)) :
    let u := (Scheme.Modules.restrictFunctor witnessOriginalFiniteOpen.ι).map
      (witnessRelaxedFivePushforwardToOriginal h₀ h₁ hA hdet D hD hJ)
    ∀ j : Fin 2, eval (actualFramedCenter (witnessRows ℂ) 8 j)
      (witnessOriginalFiniteNumerator (frame (u.app ⊤ z))) = 0 := by
  intro u j
  rw [witnessOriginalFiniteNumerator_eval]
  have h := witnessRelaxedFivePushforwardToOriginal_readout_zero h₀ h₁ hA hdet D hD hForm hJ j
    witnessOriginalFiniteOpen witnessOriginalFiniteOpen_isAffine (originalFiniteCentre j) (originalFiniteCentre_comp j)
    frame z
  change (originalFiniteCentre j).appTop (frame (u.app ⊤ z)) = 0 at h
  rw [h, map_zero]

#print axioms witnessRelaxedFivePushforwardToOriginal_finiteNumerator_vanishes

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
