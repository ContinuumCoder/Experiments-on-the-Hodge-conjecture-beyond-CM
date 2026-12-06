import MumfordUpstream.CartierRelaxedComplementIso
import MumfordUpstream.CubicWitnessModificationComplementScheme
import MumfordUpstream.CubicWitnessRelaxedFiveToOriginal
import MumfordUpstream.CubicWitnessLogDifferentials

/-! Both of the relaxed log divisors disappear on the actual common
complement. Its ordinary exterior readout is canonical. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev G := (J h₀ h₁ hA hdet D hD).ker
private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev W := witnessModificationComplementOpen h₀ h₁ hA hdet D hD
private abbrev Cartier {X Z : Scheme.{0}} (i : Z ⟶ X) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i

local instance witnessStrictOpenClosed : IsClosedImmersion (J h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

theorem witnessExceptionalIdeal_disjoint_commonComplement (x : (E h₀ h₁ hA hdet D hD).subscheme) :
    (E h₀ h₁ hA hdet D hD).subschemeι x ∉ W h₀ h₁ hA hdet D hD := by
  let I := E h₀ h₁ hA hdet D hD
  let m := M h₀ h₁ hA hdet D hD
  intro hx
  have h := witnessAlgebraicComplement_le_regularAmbient (show m.toBase (I.subschemeι x) ∈ witnessOriginalAlgebraicComplement from hx)
  have hMem : I.subschemeι x ∈ (I.support : Set m.globalModel) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x,rfl⟩
  change I.subschemeι x ∈ ((compactCubicCenterIdeal h₀ h₁ hA hdet D).comap m.toBase).radical.support at hMem
  rw [Scheme.IdealSheafData.support_radical,Scheme.IdealSheafData.support_comap] at hMem
  change m.toBase (I.subschemeι x) ∈ ((compactCubicCenterIdeal h₀ h₁ hA hdet D).support : Set cubicAmbientScheme) at hMem
  rw [compactCubicCenterIdeal_support h₀ h₁ hA hdet D hD] at hMem
  exact h hMem

theorem witnessStrictIdeal_disjoint_commonComplement (x : (G h₀ h₁ hA hdet D hD).subscheme) :
    (G h₀ h₁ hA hdet D hD).subschemeι x ∉ W h₀ h₁ hA hdet D hD := by
  let e := witnessStrictIdealToCubic h₀ h₁ hA hdet D hD
  have h := congrArg (fun (f : (G h₀ h₁ hA hdet D hD).subscheme ⟶ cubicAmbientScheme) => f x)
    (witnessStrictIdealToCubic_comm h₀ h₁ hA hdet D hD)
  intro hx
  apply witnessOriginalAlgebraicComplement_disjoint (e x)
  exact h.symm ▸ hx

private theorem strictKernelCartier (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    Cartier (G h₀ h₁ hA hdet D hD).subschemeι := by
  intro x
  obtain ⟨U,hx,t,ht,hU⟩ := hJ x
  refine ⟨U,hx,t,ht,?_⟩
  rwa [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_apply]

def witnessRelaxedFiveComplementIso (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    (witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD).restrict (W h₀ h₁ hA hdet D hD).ι ≅
      exteriorModuleSheaf (Over.mk ((W h₀ h₁ hA hdet D hD).ι ≫ (Y h₀ h₁ hA hdet D hD).hom)) 5 :=
  relaxedDoubleComplementIso (Y h₀ h₁ hA hdet D hD) (E h₀ h₁ hA hdet D hD) (G h₀ h₁ hA hdet D hD)
    (W h₀ h₁ hA hdet D hD) (witnessExceptionalIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)
    (witnessStrictIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)
    (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD)
    (cartierIdealModule_isInvertible _ (strictKernelCartier h₀ h₁ hA hdet D hD hJ)) 5

#print axioms witnessRelaxedFiveComplementIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
