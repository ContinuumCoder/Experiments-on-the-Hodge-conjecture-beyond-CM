import MumfordUpstream.CartierPullbackSelfBraiding
import MumfordUpstream.CubicWitnessPoleMapOutsideIso
import MumfordUpstream.CubicWitnessLogDenseRestriction

/-! The ideal pulled to the compact modification has ungraded
rank one and embeds in its structure module. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory BraidedCategory
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local instance witnessPoleEvaluationMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance witnessPoleEvaluationSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

private theorem idealInclusion_mono {Y Z : Scheme.{0}} (i : Z ⟶ Y) [QuasiCompact i] :
    Mono (SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion i) := by
  constructor
  intro P f g h
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply IdealModule.BundleCycles.schemeIdealModuleSectionLinear_injective i U.unop
  rw [IdealModule.BundleCycles.schemeIdealModuleSectionLinear_apply,
    IdealModule.BundleCycles.schemeIdealModuleSectionLinear_apply]
  exact ConcreteCategory.congr_hom (congrArg (fun k => k.val.app U) h) s

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev C := cubicDivisorToAmbient witnessCoefficients
private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev I {X Z : Scheme.{0}} (i : Z ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule i
private abbrev Cartier {X Z : Scheme.{0}} (i : Z ⟶ X) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i

theorem witnessPulledCubicIdeal_selfBraiding (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    let A := (Scheme.Modules.pullback (M h₀ h₁ hA hdet D hD).toBase).obj (I C)
    (β_ A A).hom = 𝟙 (A ⊗ A) := by
  let π := (M h₀ h₁ hA hdet D hD).toBase
  let U := π ⁻¹ᵁ witnessModelOutside
  let Y := (M h₀ h₁ hA hdet D hD).globalModel
  let J₀ := J h₀ h₁ hA hdet D hD
  let : IsClosedImmersion J₀ := inferInstanceAs (IsClosedImmersion
    (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
  let b := J₀.ker.subschemeι
  let f := witnessStrictIdealToCubic h₀ h₁ hA hdet D hD
  let hf := witnessStrictIdealToCubic_comm h₀ h₁ hA hdet D hD
  let a := IdealPullbackMap.BundleCycles.schemeIdealPullbackMap C b π f hf
  let hC := CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients
  have hJ' : Cartier b := by
    intro x
    obtain ⟨V,hx,t,ht,hV⟩ := hJ x
    refine ⟨V,hx,t,ht,?_⟩
    rwa [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_apply]
  let hLine := (cartierIdealModule_isInvertible C hC).pullback π
  let : IsIntegral Y := witnessModification_isIntegral h₀ h₁ hA hdet D hD
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian
    ((M h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex)
  let : IsIso ((Scheme.Modules.restrictFunctor U.ι).map a) :=
    cartierIdealPullbackMap_restrict_isIso_of_affine_kernel C b π f hf hC hJ' U
      (witnessStrictIdeal_affine_kernel_outside h₀ h₁ hA hdet D hD)
  let : Mono a := mono_of_invertible_restrict_isIso hLine U (witnessCompactModification_outside_dense h₀ h₁ hA hdet D hD) a
  let i := SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion b
  let : Mono i := idealInclusion_mono b
  exact invertible_selfBraiding_of_mono_to_unit hLine (a ≫ i ≫ (TensorSections.monoidalUnitObjIso Y).inv)

#print axioms witnessPulledCubicIdeal_selfBraiding

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
