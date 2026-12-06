import MumfordUpstream.CubicWitnessGlobalCentreReadout
import MumfordUpstream.CubicWitnessOriginalGlobalHolomorphic
import MumfordUpstream.AmbientOpenSectionFrame

/-! The verified centre vanishing transports to evaluation of every
local coefficient of the global top form on the original scheme. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial MonoidalCategory
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti Open
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open AlgebraicExteriorModuleSheaf MumfordUpstream.AmbientOpenSectionFrame

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option maxRecDepth 7000

local instance originalCentreMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private abbrev Z := compactAmbientSchemeOver
private abbrev P := Dual.Scheme.Modules.dualObj
  (SchemeIdealModule.BundleCycles.schemeIdealModule (cubicDivisorToAmbient witnessCoefficients))
private abbrev Q := exteriorModuleSheaf Z 5 ⊗ (P ⊗ P)

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev π := (witnessCompactModification h₀ h₁ hA hdet D hD).toBase
private abbrev L := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev Cartier {X U : Scheme.{0}} (i : U ⟶ X) := Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i

variable (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
  κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
  witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)

private def sectionOfEqualModule {X : Scheme.{0}} {M N : X.Modules} (h : M = N)
    (s : Γ(M,⊤)) : Γ(N,⊤) := h ▸ s

private def coefficientOfEqualModule {X : Scheme.{0}} {M N : X.Modules} (h : M = N) (U : X.Opens)
    (f : Γ(N,U) →ₗ[Γ(X,U)] Γ(X,U)) : Γ(M,U) →ₗ[Γ(X,U)] Γ(X,U) := h.symm ▸ f

def witnessRelaxedFiveOriginalNativeSection (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (w : Γ(L h₀ h₁ hA hdet D hD,⊤)) : Γ(Q,⊤) :=
  sectionOfEqualModule originalPoleModules_eq (witnessRelaxedFiveGlobalToOriginal h₀ h₁ hA hdet D hD hJ w)

private theorem sectionOfEqualModule_heq {X : Scheme.{0}} {M N : X.Modules} (h : M = N)
    (s : Γ(M,⊤)) : HEq s (sectionOfEqualModule h s) := by
  subst N
  rfl

theorem witnessRelaxedFiveOriginalNativeSection_heq (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (w : Γ(L h₀ h₁ hA hdet D hD,⊤)) :
    HEq (witnessRelaxedFiveGlobalToOriginal h₀ h₁ hA hdet D hD hJ w)
      (witnessRelaxedFiveOriginalNativeSection h₀ h₁ hA hdet D hD hJ w) :=
  sectionOfEqualModule_heq originalPoleModules_eq _

private theorem evaluationOfVanishingRingHom {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (a : R) (h : f a = 0) : g (f a) = 0 := by
  rw [h,map_zero]

private theorem sectionEvaluationOn_eq_zero_of_restrict {X : Over complexBase}
    (U : X.left.Opens) (N : X.left.Modules) (f : Γ(N,U) →ₗ[Γ(X.left,U)] Γ(X.left,U))
    (s : Γ(N,⊤)) (p : AffineIsoEvaluation.analyticOpen X U)
    (h : let x := (AffineIsoEvaluation.openPointHomeomorph X U).symm p
         x.left.appTop (U.topIso.inv (f (N.val.map (homOfLE le_top).op s))) = 0) :
    AffineIsoEvaluation.sectionEvaluationOn X U (f (N.val.map (homOfLE le_top).op s)) p = 0 := by
  let x := (AffineIsoEvaluation.openPointHomeomorph X U).symm p
  let f₀ := x.left.appTop.hom
  let g₀ := (Scheme.ΓSpecIso (.of ℂ)).hom.hom
  let r₀ := U.topIso.inv (f (N.val.map (homOfLE le_top).op s))
  change g₀ (f₀ r₀) = 0
  exact evaluationOfVanishingRingHom f₀ g₀ r₀ h

private theorem sectionEvaluationOn_eq_zero_of_module_eq {X : Over complexBase}
    {M N : X.left.Modules} (hN : M = N) (U : X.left.Opens)
    (f : Γ(N,U) →ₗ[Γ(X.left,U)] Γ(X.left,U)) (p : AffineIsoEvaluation.analyticOpen X U)
    (s : Γ(M,⊤))
    (h : ∀ ψ : Γ(M,U) →ₗ[Γ(X.left,U)] Γ(X.left,U), let x := (AffineIsoEvaluation.openPointHomeomorph X U).symm p
      x.left.appTop (U.topIso.inv (ψ (M.val.map (homOfLE le_top).op s))) = 0) :
    AffineIsoEvaluation.sectionEvaluationOn X U (f (N.val.map (homOfLE le_top).op (sectionOfEqualModule hN s))) p = 0 := by
  subst N
  exact sectionEvaluationOn_eq_zero_of_restrict U M f s p (h f)

include hForm in
theorem witnessRelaxedFiveOriginalCentreEvaluation_zero
    (hJ : Cartier (J h₀ h₁ hA hdet D hD)) (k : Fin 2)
    (U : Z.left.affineOpens) (p : AffineIsoEvaluation.analyticOpen Z U.1)
    (hp : p.val.left = witnessOriginalCentrePoint k)
    (f : Γ(Q,U.1) →ₗ[Γ(Z.left,U.1)] Γ(Z.left,U.1)) (w : Γ(L h₀ h₁ hA hdet D hD,⊤)) :
    AffineIsoEvaluation.sectionEvaluationOn Z U.1
      (f (Q.val.map (homOfLE le_top).op (witnessRelaxedFiveOriginalNativeSection h₀ h₁ hA hdet D hD hJ w))) p = 0 := by
  let V : Z.left.Opens := U.1
  let x := (AffineIsoEvaluation.openPointHomeomorph Z V).symm p
  have hx : x.left ≫ V.ι = witnessOriginalCentrePoint k := by
    have h := congrArg Subtype.val ((AffineIsoEvaluation.openPointHomeomorph Z V).apply_symm_apply p)
    rw [AffineIsoEvaluation.openPointHomeomorph_val] at h
    exact (congrArg (fun q => q.left) h).trans hp
  let M : Z.left.Modules := witnessOriginalDoublePoleModule
  let t : Γ(M,⊤) := witnessRelaxedFiveGlobalToOriginal h₀ h₁ hA hdet D hD hJ w
  refine sectionEvaluationOn_eq_zero_of_module_eq (X := Z) (M := M) (N := Q) originalPoleModules_eq V f p t ?_
  intro ψ
  exact witnessRelaxedFiveGlobalToOriginal_readout_zero h₀ h₁ hA hdet D hD hForm hJ k V U.property x.left hx ψ w

#print axioms witnessRelaxedFiveOriginalCentreEvaluation_zero

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
