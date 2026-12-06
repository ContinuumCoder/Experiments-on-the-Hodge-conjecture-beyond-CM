import MumfordUpstream.CubicWitnessStrictPoleEvaluation
import MumfordUpstream.CubicWitnessRelaxedFiveToOriginal
import MumfordUpstream.CartierPoleTautologicalPullback
import MumfordUpstream.DoubleSectionTensorCalculus

/-! The actual compact-to-original double-pole map agrees with
ordinary pullback on the embedded regular coefficient. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MonoidalCategory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000

local instance witnessRegularPoleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance witnessRegularPoleSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev C := cubicDivisorToAmbient witnessCoefficients
private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev π := (M h₀ h₁ hA hdet D hD).toBase
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev G := (J h₀ h₁ hA hdet D hD).ker.subschemeι
private abbrev S := witnessCompactExceptionalLogForms h₀ h₁ hA hdet D hD 5
private abbrev I {X Z : Scheme.{0}} (i : Z ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule i
private abbrev P {X Z : Scheme.{0}} (i : Z ⟶ X) := Dual.Scheme.Modules.dualObj (I i)
private abbrev s {X Z : Scheme.{0}} (i : Z ⟶ X) :=
  dualSectionOfHom (SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion i)
private abbrev Cartier {X Z : Scheme.{0}} (i : Z ⟶ X) :=
  Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i

private theorem witnessStrictPole_tautological (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    let F := Scheme.Modules.pullback (π h₀ h₁ hA hdet D hD)
    letI : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal _
    s (G h₀ h₁ hA hdet D hD) ≫ witnessStrictPoleToOriginal h₀ h₁ hA hdet D hD hJ =
      (Functor.Monoidal.εIso F).hom ≫ F.map (s C) := by
  unfold witnessStrictPoleToOriginal
  exact cartierPoleMapFromSquare_tautological C (G h₀ h₁ hA hdet D hD)
    (π h₀ h₁ hA hdet D hD) _ _ _ _ (witnessPulledCubicIdeal_selfBraiding h₀ h₁ hA hdet D hD hJ)

theorem witnessRelaxedFivePushforwardToOriginal_regular (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    let p := π h₀ h₁ hA hdet D hD
    let L := S h₀ h₁ hA hdet D hD
    witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD 5 ≫
      (Scheme.Modules.pushforward p).map (tensorDoubleWithSection (s (G h₀ h₁ hA hdet D hD)) L) ≫
      witnessRelaxedFivePushforwardToOriginal h₀ h₁ hA hdet D hD hJ =
      tensorDoubleWithSection (s C) (exteriorModuleSheaf cubicAmbientOverComplex 5) := by
  let p := π h₀ h₁ hA hdet D hD
  let L := S h₀ h₁ hA hdet D hD
  let U := Scheme.Modules.pushforward p
  let F := Scheme.Modules.pullback p
  let : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal p
  let hC := cartierIdealModule_isInvertible C (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
  let e := invertibleDualDoubleProjectionIso p (I C) hC L
  let g := G h₀ h₁ hA hdet D hD
  let a := witnessStrictPoleToOriginal h₀ h₁ hA hdet D hD hJ
  let v := witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD 5
  let : IsIso v := witnessCompactOrdinaryToExceptionalLogPushforward_isIso h₀ h₁ hA hdet D hD 5
  let t := (Functor.Monoidal.εIso F).hom ≫ F.map (s C)
  have h₁' : tensorDoubleWithSection (s g) L ≫ ((𝟙 L) ⊗ₘ (a ⊗ₘ a)) =
      tensorDoubleWithSection t L := by
    rw [tensorDoubleWithSection_naturality,Category.id_comp]
    exact congrArg (fun z => tensorDoubleWithSection z L)
      (witnessStrictPole_tautological h₀ h₁ hA hdet D hD hJ)
  have h₂' : U.map (tensorDoubleWithSection t L) ≫ e.hom =
      tensorDoubleWithSection (s C) (U.obj L) :=
    doubleProjection_tensorDoubleWithSection p (I C) hC (s C) L
  have h₃' := tensorDoubleWithSection_naturality (s C) (𝟙 (P C)) (inv v)
  simp only [id_tensorHom_id,Category.comp_id] at h₃'
  change v ≫ U.map (tensorDoubleWithSection (s g) L) ≫ U.map ((𝟙 L) ⊗ₘ (a ⊗ₘ a)) ≫
      e.hom ≫ (inv v ⊗ₘ 𝟙 (P C ⊗ P C)) = _
  rw [← U.map_comp_assoc,h₁',reassoc_of% h₂',h₃',IsIso.hom_inv_id_assoc]

#print axioms witnessRelaxedFivePushforwardToOriginal_regular

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
