import MumfordUpstream.CubicWitnessPoleMapOutsideIso
import MumfordUpstream.CubicWitnessRelaxedFiveToOriginal

/-! The canonical relaxed top coefficient is identified with the
ordinary double pole over the complement of the two marked centres. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
open AlgebraicExteriorModuleSheaf
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

local instance topPoleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance topPoleSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev Cartier {X Z : Scheme.{0}} (i : Z ⟶ X) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i

theorem witnessRelaxedFivePushforwardToOriginal_restrict_isIso_outside (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    IsIso ((Scheme.Modules.restrictFunctor witnessModelOutside.ι).map
      (witnessRelaxedFivePushforwardToOriginal h₀ h₁ hA hdet D hD hJ)) := by
  let f := (M h₀ h₁ hA hdet D hD).toBase
  let S := witnessCompactExceptionalLogForms h₀ h₁ hA hdet D hD 5
  let O := f ⁻¹ᵁ witnessModelOutside
  let G := Scheme.Modules.restrictFunctor witnessModelOutside.ι
  let T := Scheme.Modules.restrictFunctor O.ι
  let F := Scheme.Modules.pushforward f
  let F' := Scheme.Modules.pushforward (f ∣_ witnessModelOutside)
  let a := witnessStrictPoleToOriginal h₀ h₁ hA hdet D hD hJ
  let : IsIso ((Scheme.Modules.pullback O.ι).map a) :=
    witnessStrictPoleToOriginal_pullback_isIso_outside h₀ h₁ hA hdet D hD hJ
  let : IsIso ((Scheme.Modules.pullback O.ι).map (a ⊗ₘ a)) :=
    map_tensorHom_isIso_of_map_isIso O.ι a a
  let b := (𝟙 S) ⊗ₘ (a ⊗ₘ a)
  have e₁ : IsIso (T.map b) := (map_isIso_iff_of_naturalIso (Scheme.Modules.restrictFunctorIsoPullback O.ι) b).mpr
    (map_tensorHom_isIso_of_map_isIso O.ι (𝟙 S) (a ⊗ₘ a))
  let e := ModuleRestrictPushforward.Scheme.Modules.restrictPushforwardIsoOfIsPullback f (f ∣_ witnessModelOutside)
    O.ι witnessModelOutside.ι (isPullback_morphismRestrict f witnessModelOutside)
  let : IsIso (F'.map (T.map b)) := by
    let : IsIso (T.map b) := e₁
    infer_instance
  let : IsIso (G.map (F.map b)) :=
    (map_isIso_iff_of_naturalIso e b).mpr (show IsIso (F'.map (T.map b)) from inferInstance)
  let v := witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD 5
  let : IsIso v := witnessCompactOrdinaryToExceptionalLogPushforward_isIso h₀ h₁ hA hdet D hD 5
  unfold witnessRelaxedFivePushforwardToOriginal
  simp only [Functor.map_comp]
  infer_instance

#print axioms witnessRelaxedFivePushforwardToOriginal_restrict_isIso_outside

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
