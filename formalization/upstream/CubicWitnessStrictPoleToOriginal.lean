import MumfordUpstream.CartierPoleMapFromSquare
import MumfordUpstream.CubicWitnessAlgebraicStrictTransform
import MumfordUpstream.CubicAmbientCartier

/-! The compact strict transform has an actual morphism to the
original cubic, and its pole line maps to the pulled-back cubic pole. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev c := cubicDivisorToAmbient witnessCoefficients
private abbrev I {X Z : Scheme.{0}} (i : Z ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule i
private abbrev P {X Z : Scheme.{0}} (i : Z ⟶ X) := Dual.Scheme.Modules.dualObj (I i)
private abbrev Cartier {X Z : Scheme.{0}} (i : Z ⟶ X) :=
  Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i

local instance witnessStrictPoleClosed : IsClosedImmersion (J h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

/-- The scheme defining the strict ideal maps to the original
cubic through the total inverse image. -/
def witnessStrictIdealToCubic :
    (J h₀ h₁ hA hdet D hD).ker.subscheme ⟶ cubicDivisorScheme witnessCoefficients := by
  let f := (M h₀ h₁ hA hdet D hD).toBase
  let p := pullback.fst f c
  let s := witnessGlobalStrictParameter h₀ h₁ hA hdet D hD
  have h : p.ker ≤ s.ker := Scheme.Hom.le_ker_comp (witnessGlobalRegularPullback h₀ h₁ hA hdet D hD).ι p
  refine IsClosedImmersion.lift p (J h₀ h₁ hA hdet D hD).ker.subschemeι ?_ ≫ pullback.snd f c
  rw [Scheme.IdealSheafData.ker_subschemeι]
  change p.ker ≤ s.imageι.ker
  rw [Scheme.IdealSheafData.ker_subschemeι]
  exact h

theorem witnessStrictIdealToCubic_comm :
    witnessStrictIdealToCubic h₀ h₁ hA hdet D hD ≫ c =
      (J h₀ h₁ hA hdet D hD).ker.subschemeι ≫ (M h₀ h₁ hA hdet D hD).toBase := by
  unfold witnessStrictIdealToCubic
  rw [Category.assoc, ← pullback.condition, IsClosedImmersion.lift_fac_assoc]

private theorem witnessStrictKernelCartier (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    Cartier (J h₀ h₁ hA hdet D hD).ker.subschemeι := by
  intro x
  obtain ⟨U,hx,t,ht,hU⟩ := hJ x
  refine ⟨U,hx,t,ht,?_⟩
  rwa [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_apply]

/-- A single strict pole maps to the pulled-back original cubic
pole along the actual compact modification. -/
def witnessStrictPoleToOriginal (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    P (J h₀ h₁ hA hdet D hD).ker.subschemeι ⟶
      (Scheme.Modules.pullback (M h₀ h₁ hA hdet D hD).toBase).obj (P c) :=
  cartierPoleMapFromSquare c (J h₀ h₁ hA hdet D hD).ker.subschemeι (M h₀ h₁ hA hdet D hD).toBase
    (witnessStrictIdealToCubic h₀ h₁ hA hdet D hD)
    (witnessStrictIdealToCubic_comm h₀ h₁ hA hdet D hD)
    (cartierIdealModule_isInvertible c (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients))
    (cartierIdealModule_isInvertible _ (witnessStrictKernelCartier h₀ h₁ hA hdet D hD hJ))

#print axioms witnessStrictIdealToCubic_comm
#print axioms witnessStrictPoleToOriginal

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
