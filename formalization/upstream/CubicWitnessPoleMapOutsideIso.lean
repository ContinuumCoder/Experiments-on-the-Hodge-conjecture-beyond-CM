import MumfordUpstream.CartierIdealPullbackOpenIso
import MumfordUpstream.CubicWitnessOutsideIdealMap
import MumfordUpstream.CubicWitnessRelaxedFourToOriginal
import OAI.AlgebraicGeometry.SheafCohomology.Projective.ModuleRestrictPushforward

/-! The canonical relaxed simple-pole comparison is an isomorphism
away from the two marked centres. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem map_isIso_iff_of_naturalIso {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (x : A ⟶ B) :
    IsIso (F.map x) ↔ IsIso (G.map x) := by
  have h₀ : F.map x = e.hom.app A ≫ G.map x ≫ e.inv.app B := by
    rw [← e.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
  have h₁ : G.map x = e.inv.app A ≫ F.map x ≫ e.hom.app B := by
    rw [← e.inv.naturality_assoc, Iso.inv_hom_id_app, Category.comp_id]
  constructor
  · intro hx
    rw [h₁]
    infer_instance
  · intro hx
    rw [h₀]
    infer_instance

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance witnessOutsidePoleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance witnessOutsidePoleSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev c := cubicDivisorToAmbient witnessCoefficients
private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev I {X Z : Scheme.{0}} (i : Z ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule i
private abbrev P {X Z : Scheme.{0}} (i : Z ⟶ X) := Dual.Scheme.Modules.dualObj (I i)
private abbrev Cartier {X Z : Scheme.{0}} (i : Z ⟶ X) := Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i

local instance witnessOutsideStrictClosed : IsClosedImmersion (J h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

private theorem strictKernelCartier (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    Cartier (J h₀ h₁ hA hdet D hD).ker.subschemeι := by
  intro x
  obtain ⟨U,hx,t,ht,hU⟩ := hJ x
  refine ⟨U,hx,t,ht,?_⟩
  rwa [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_apply]

theorem witnessStrictPoleToOriginal_pullback_isIso_outside (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    IsIso ((Scheme.Modules.pullback ((M h₀ h₁ hA hdet D hD).toBase ⁻¹ᵁ witnessModelOutside).ι).map
      (witnessStrictPoleToOriginal h₀ h₁ hA hdet D hD hJ)) := by
  let f := (M h₀ h₁ hA hdet D hD).toBase
  let j := (J h₀ h₁ hA hdet D hD).ker.subschemeι
  let g := witnessStrictIdealToCubic h₀ h₁ hA hdet D hD
  let h := witnessStrictIdealToCubic_comm h₀ h₁ hA hdet D hD
  let O := f ⁻¹ᵁ witnessModelOutside
  let : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (J h₀ h₁ hA hdet D hD).ker.subschemeι)
  let hc := CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients
  let hj := strictKernelCartier h₀ h₁ hA hdet D hD hJ
  let a := IdealPullbackMap.BundleCycles.schemeIdealPullbackMap c j f g h
  have e := cartierIdealPullbackMap_restrict_isIso_of_affine_kernel c j f g h hc hj O
    (witnessStrictIdeal_affine_kernel_outside h₀ h₁ hA hdet D hD)
  have e' : IsIso ((Scheme.Modules.pullback O.ι).map a) :=
    (map_isIso_iff_of_naturalIso (Scheme.Modules.restrictFunctorIsoPullback O.ι) a).mp e
  exact cartierPoleMapFromSquare_pullback_isIso c j f g h (cartierIdealModule_isInvertible c hc)
    (cartierIdealModule_isInvertible j hj) O.ι e'

theorem witnessRelaxedFourPushforwardToOriginal_restrict_isIso_outside (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    IsIso ((Scheme.Modules.restrictFunctor witnessModelOutside.ι).map
      (witnessRelaxedFourPushforwardToOriginal h₀ h₁ hA hdet D hD hJ)) := by
  let f := (M h₀ h₁ hA hdet D hD).toBase
  let S := witnessCompactExceptionalLogForms h₀ h₁ hA hdet D hD 4
  let O := f ⁻¹ᵁ witnessModelOutside
  let G := Scheme.Modules.restrictFunctor witnessModelOutside.ι
  let T := Scheme.Modules.restrictFunctor O.ι
  let F := Scheme.Modules.pushforward f
  let F' := Scheme.Modules.pushforward (f ∣_ witnessModelOutside)
  let a := witnessStrictPoleToOriginal h₀ h₁ hA hdet D hD hJ
  let : IsIso ((Scheme.Modules.pullback O.ι).map a) :=
    witnessStrictPoleToOriginal_pullback_isIso_outside h₀ h₁ hA hdet D hD hJ
  let b := (𝟙 S) ⊗ₘ a
  have e₁ : IsIso (T.map b) := (map_isIso_iff_of_naturalIso (Scheme.Modules.restrictFunctorIsoPullback O.ι) b).mpr
    (map_tensorHom_isIso_of_map_isIso O.ι (𝟙 S) a)
  let e := ModuleRestrictPushforward.Scheme.Modules.restrictPushforwardIsoOfIsPullback f (f ∣_ witnessModelOutside)
    O.ι witnessModelOutside.ι (isPullback_morphismRestrict f witnessModelOutside)
  let : IsIso (F'.map (T.map b)) := by
    let : IsIso (T.map b) := e₁
    infer_instance
  let : IsIso (G.map (F.map b)) :=
    (map_isIso_iff_of_naturalIso e b).mpr (show IsIso (F'.map (T.map b)) from inferInstance)
  let v := witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD 4
  let : IsIso v := witnessCompactOrdinaryToExceptionalLogPushforward_isIso h₀ h₁ hA hdet D hD 4
  unfold witnessRelaxedFourPushforwardToOriginal
  simp only [Functor.map_comp]
  infer_instance

#print axioms witnessStrictPoleToOriginal_pullback_isIso_outside
#print axioms witnessRelaxedFourPushforwardToOriginal_restrict_isIso_outside

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
