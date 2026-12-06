import MumfordUpstream.RelativeProjectiveBlowupEmbedding
import OAI.AlgebraicGeometry.Resolution.Blowups.GlobalBlowup.Projectivity
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc

/-! Relative Rees blowups admit a projective embedding with a single ambient projective space for the fibres. -/

namespace MumfordUpstream.RelativeProjectiveBlowup

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Resolution.Blowups
open GlobalBlowup.Data.Construction
open Relative.ProductCharts.Construction
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Projective.Flatness.GradedHilbert
open OAI.AlgebraicGeometry.Resolution.Blowups.PolynomialProjectiveBaseChange.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

private def idProjective (n : ℕ) : ProjectivePresentation (projectiveSpace n) (projectiveSpaceToBase n) :=
  ⟨n,𝟙 _,inferInstance,Category.id_comp _⟩

/-- A relative embedding of the base of a global Rees blowup induces one
embedding of its blowup into a fixed complex projective space times the base. -/
theorem exists_globalBlowup_relativeProjectiveEmbedding
    {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] {X : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Spec (.of R))
    (n : ℕ) (e : X ⟶ Proj (Coordinates.grading R n)) [IsClosedImmersion e]
    (he : e ≫ projectiveStructureMap (Coordinates.grading R n) = f)
    [LocallyOfFiniteType (f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    (I : X.IdealSheafData) (hI : I ≠ ⊥) :
    ∃ (N : ℕ) (j : globalBlowup I hI ⟶ pullback (projectiveSpaceToBase N)
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))),
      IsClosedImmersion j ∧ j ≫ pullback.snd _ _ = globalBlowupToBase I hI ≫ f := by
  let σ := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  let q := projectiveSpaceToBase n
  let Q := Coordinates.projectiveCenterEquations e I
  let p := projectiveSpaceToBase Q.dimension
  let H := polynomialProjective_isPullback (R := ℂ) (S := R) (n := n)
  let e₀ : X ⟶ pullback q σ := e ≫ H.isoPullback.hom
  let : IsClosedImmersion e₀ := inferInstanceAs (IsClosedImmersion (e ≫ H.isoPullback.hom))
  have he₀ : e₀ ≫ pullback.snd q σ = f := by
    have h : H.isoPullback.hom ≫ pullback.snd q σ = projectiveStructureMap (Coordinates.grading R n) :=
      H.isoPullback_hom_snd
    exact (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) h).trans he)
  let β := pullback.fst q σ ≫ q
  have hβ : e₀ ≫ β = f ≫ σ := by
    change e₀ ≫ pullback.fst q σ ≫ q = _
    rw [pullback.condition,← Category.assoc,he₀]
  let k := Embedding.globalBlowupProjectiveEmbedding Q hI (f ≫ σ)
  let : IsClosedImmersion k := Embedding.globalBlowupProjectiveEmbedding_isClosedImmersion Q hI (f ≫ σ)
  have hkβ : (k ≫ pullback.fst p (f ≫ σ)) ≫ p = (k ≫ pullback.snd p (f ≫ σ)) ≫ (e₀ ≫ β) := by
    rw [hβ,Category.assoc,Category.assoc,pullback.condition]
  have hkσ : (k ≫ pullback.fst p (f ≫ σ)) ≫ p = (k ≫ pullback.snd p (f ≫ σ)) ≫ (f ≫ σ) := by
    rw [Category.assoc,Category.assoc,pullback.condition]
  let k₀ : globalBlowup I hI ⟶ pullback p (e₀ ≫ β) :=
    pullback.lift (k ≫ pullback.fst p (f ≫ σ)) (k ≫ pullback.snd p (f ≫ σ)) hkβ
  have hkEq : k = pullback.lift (k ≫ pullback.fst p (f ≫ σ)) (k ≫ pullback.snd p (f ≫ σ)) hkσ := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).symm
  let : IsClosedImmersion k₀ := (pair_isClosedImmersion_iff_of_base_eq p _ _ hβ hkβ hkσ).mpr
    (hkEq ▸ (inferInstance : IsClosedImmersion k))
  let k₁ := relativeProductChartMap p β e₀
  let : IsClosedImmersion k₁ := MorphismProperty.of_isPullback (relativeProductChart_isPullback p β e₀).flip inferInstance
  let T := (pullbackAssoc p q q σ).inv
  let g := pullback.snd p q ≫ q
  let S := Albanese.Construction.SegreClosed.tensorProjectivePresentation (Over.mk p) (Over.mk q)
    (idProjective Q.dimension) (idProjective n)
  let : IsClosedImmersion S.embedding := S.closedImmersion
  have hS : S.embedding ≫ projectiveSpaceToBase S.ambientDimension = g := S.over_base.trans pullback.condition
  let r : pullback g σ ⟶ pullback (projectiveSpaceToBase S.ambientDimension) σ :=
    pullback.lift (pullback.fst g σ ≫ S.embedding) (pullback.snd g σ)
      (by rw [Category.assoc,hS,pullback.condition])
  have hr : r ≫ pullback.snd (projectiveSpaceToBase S.ambientDimension) σ = pullback.snd g σ :=
    pullback.lift_snd _ _ _
  have hR : IsPullback (pullback.fst g σ) r S.embedding (pullback.fst (projectiveSpaceToBase S.ambientDimension) σ) := by
    have Ho : IsPullback (pullback.fst g σ) (r ≫ pullback.snd _ _)
        (S.embedding ≫ projectiveSpaceToBase S.ambientDimension) σ := by
      rw [hr,hS]
      exact IsPullback.of_hasPullback g σ
    exact Ho.of_bot (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
  let : IsClosedImmersion r := MorphismProperty.of_isPullback hR inferInstance
  refine ⟨S.ambientDimension,k₀ ≫ k₁ ≫ T ≫ r,inferInstance,?_⟩
  have hk₀ : k₀ ≫ pullback.snd p (e₀ ≫ β) = globalBlowupToBase I hI :=
    (pullback.lift_snd _ _ _).trans (Embedding.globalBlowupProjectiveEmbedding_snd Q hI (f ≫ σ))
  have hk₁ : k₁ ≫ pullback.snd p β ≫ pullback.snd q σ = pullback.snd p (e₀ ≫ β) ≫ f := by
    have h : k₁ ≫ pullback.snd p β = pullback.snd p (e₀ ≫ β) ≫ e₀ := relativeProductChartMap_snd p β e₀
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd q σ) h).trans
      ((Category.assoc _ _ _).trans (congrArg (pullback.snd p (e₀ ≫ β) ≫ ·) he₀)))
  have hT : T ≫ pullback.snd g σ = pullback.snd p β ≫ pullback.snd q σ := pullbackAssoc_inv_snd p q q σ
  calc
    _ = k₀ ≫ k₁ ≫ pullback.snd p β ≫ pullback.snd q σ := by
      simp only [Category.assoc]
      exact (congrArg (fun u => k₀ ≫ k₁ ≫ T ≫ u) hr).trans (congrArg (fun u => k₀ ≫ k₁ ≫ u) hT)
    _ = k₀ ≫ pullback.snd p (e₀ ≫ β) ≫ f := congrArg (k₀ ≫ ·) hk₁
    _ = _ := by rw [← Category.assoc,hk₀]

#print axioms exists_globalBlowup_relativeProjectiveEmbedding

end
end MumfordUpstream.RelativeProjectiveBlowup
