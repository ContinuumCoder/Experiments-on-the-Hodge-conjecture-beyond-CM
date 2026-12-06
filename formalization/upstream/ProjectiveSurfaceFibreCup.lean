import MumfordUpstream.ProjectiveSmoothFibreBettiBound
import MumfordUpstream.ProjectiveFubiniStudyRestriction
import MumfordUpstream.ProjectiveTopCupIso

/-! The global Fubini–Study square induces an isomorphism from degree
zero on each actual smooth projective surface fibre. -/

namespace MumfordUpstream.PrincipalCurveFibre

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Betti
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveScheme.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.Powers.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback
open OAI.PiExponent

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev B := Over.mk (ProjectiveLine.structureMap ℂ)
private abbrev top := schemeComplexPointsFunctor.obj

local instance projectiveSurfaceFibreCupSeparated : IsSeparated B.hom :=
  inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))

variable (W : Variety) (f : W.toOver ⟶ B) (s : schemeComplexPoints B)
  (h : Smooth (actualComplexFibre f s).hom)

private abbrev P := smoothScalarFibrePresentation W f s h
private abbrev j := complexFibreProjection f s
private abbrev i (C : irreducibleComponents (P W f s h).carrier) := (P W f s h).componentInclusionOver C
private abbrev Z (C : irreducibleComponents (P W f s h).carrier) := (P W f s h).componentVariety C

theorem scalarFibre_component_fubiniStudySquare
    (C : irreducibleComponents (P W f s h).carrier) :
    pullback (i W f s h C ≫ j W f s) 4 (fubiniStudyPowerQ W 2) =
      fubiniStudyPowerQ (Z W f s h C) 2 := by
  let X := Z W f s h C
  let fC := i W f s h C ≫ j W f s
  have ht : X.ambientDimension = W.ambientDimension := rfl
  have hCoord : Fin (X.ambientDimension + 1) = Fin (W.ambientDimension + 1) := congrArg (fun m => Fin (m + 1)) ht
  have he : projectiveEmbeddingMap X = fC ≫ projectiveEmbeddingMap W := by
    apply Over.OverMorphism.ext
    change (i W f s h C).left ≫ ((j W f s).left ≫ W.presentation.embedding) =
      ((i W f s h C).left ≫ (j W f s).left) ≫ W.presentation.embedding
    exact (Category.assoc _ _ _).symm
  have hMaps : projectiveEmbeddingCoordinates X =
      projectiveEmbeddingCoordinates W ∘ schemeComplexPoints.map fC := by
    funext x
    let e := (ComplexPoints.Analytic.ProjectiveScheme.projectiveSchemePointHomeomorph W.ambientDimension).symm
    change e (schemeComplexPoints.map (projectiveEmbeddingMap X) x) =
      e (schemeComplexPoints.map (projectiveEmbeddingMap W) (schemeComplexPoints.map fC x))
    rw [he]
    exact congrArg e (congrArg (fun k => k x) (schemeComplexPointsFunctor.map_comp fC (projectiveEmbeddingMap W)))
  have hRead : (hCoord ▸ projectiveEmbeddingCoordinates X :
      X.analyticSpace → Projectivization ℂ (Fin (W.ambientDimension + 1) → ℂ)) =
        projectiveEmbeddingCoordinates W ∘ schemeComplexPoints.map fC := hMaps
  exact fubiniStudySquareQ_pullback X W fC hCoord hRead

include h in
/-- Cup product with the actual restricted global class identifies the
degree-zero and fourth cohomology of the whole fibre. -/
theorem scalarFibre_fubiniStudySquareCup_isIso (hf : IsDominant f.left)
    (hW : W.complexDimension = 3) :
    IsIso (ModuleCat.ofHom (singularCohomologyCup (top (actualComplexFibre f s)) 4 0
      (schemeBettiMap Q 4 (j W f s) (fubiniStudyPowerQ W 2)))) := by
  let B₀ := P W f s h
  let a := fubiniStudyPowerQ W 2
  let b := schemeBettiMap Q 4 (j W f s) a
  let T := top (actualComplexFibre f s)
  let F := singularCohomologyCup T 4 0 b
  let D (C : irreducibleComponents B₀.carrier) :=
    singularCohomologyCup (TopCat.of (Z W f s h C).analyticSpace) 4 0 (fubiniStudyPowerQ (Z W f s h C) 2)
  have read (z : schemeBetti Q B₀.toOver 0) (C : irreducibleComponents B₀.carrier) :
      B₀.componentBettiEquiv Q 4 (F z) C = D C (B₀.componentBettiEquiv Q 0 z C) := by
    rw [B₀.componentBettiEquiv_apply, B₀.componentBettiEquiv_apply]
    let e := i W f s h C
    have hC := singularCohomologyCup_pullback (schemeComplexPointsFunctor.map e) 4 0 b z
    change schemeBettiMap Q 4 e (F z) = singularCohomologyCup
      (TopCat.of (Z W f s h C).analyticSpace) 4 0
      (schemeBettiMap Q 4 e b) (schemeBettiMap Q 0 e z) at hC
    change _ = D C (schemeBettiMap Q 0 e z)
    have hb : schemeBettiMap Q 4 e b = pullback (e ≫ j W f s) 4 a := by
      exact (ConcreteCategory.congr_hom
        ((schemeBettiFunctor Q 4).map_comp (j W f s).op e.op) a).symm
    rw [hb, scalarFibre_component_fubiniStudySquare W f s h C] at hC
    exact hC
  have bij (C : irreducibleComponents B₀.carrier) : Function.Bijective (D C) := by
    have hC := smoothScalarFibre_component_dimension W f hf s h C
    change (Z W f s h C).complexDimension + 1 = W.complexDimension at hC
    rw [hW] at hC
    have hdim : (Z W f s h C).complexDimension = 2 := Nat.add_right_cancel hC
    have hn := fubiniStudyPowerQ_top_ne_zero (Z W f s h C) 1 hdim.symm
    have htop : 4 = 2 * (Z W f s h C).complexDimension := by rw [hdim]
    let _ : IsIso (ModuleCat.ofHom (D C)) := projectiveTopCup_isIso _ 4 htop _ hn
    exact ConcreteCategory.bijective_of_isIso (ModuleCat.ofHom (D C))
  apply (ConcreteCategory.isIso_iff_bijective (ModuleCat.ofHom F)).mpr
  change Function.Bijective F
  constructor
  · intro x y hxy
    apply (B₀.componentBettiEquiv Q 0).injective
    funext C
    apply (bij C).injective
    rw [← read x C, ← read y C, hxy]
  · intro x
    choose a' ha' using fun C => (bij C).surjective (B₀.componentBettiEquiv Q 4 x C)
    refine ⟨(B₀.componentBettiEquiv Q 0).symm a',?_⟩
    apply (B₀.componentBettiEquiv Q 4).injective
    funext C
    rw [read, LinearEquiv.apply_symm_apply]
    exact ha' C

#print axioms scalarFibre_component_fubiniStudySquare
#print axioms scalarFibre_fubiniStudySquareCup_isIso

end
end MumfordUpstream.PrincipalCurveFibre
