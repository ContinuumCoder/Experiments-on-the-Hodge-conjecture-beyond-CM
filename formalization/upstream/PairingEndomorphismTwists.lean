import MumfordUpstream.ExternalKunneth
import MumfordUpstream.CorrespondenceCombinations
import MumfordUpstream.RationalAbelianActions
import OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed
import OAI.AlgebraicGeometry.AbelianVariety.AnalyticGroup
import OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe
import Mathlib.RingTheory.Trace.Basic

/-! Twisting a mixed divisor by the rational endomorphisms of the auxiliary
abelian variety in Section 4. Each integral term is pulled back by the
actual product morphism. Rational and splitting-field coefficients are
then taken in the space of divisor classes.
-/

namespace Mumford.PairingEndomorphismTwists

open CategoryTheory CartesianMonoidalCategory
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.GroupEndomorphismRing
open Cohomology.Singular.Functor
open ExternalCupKoszul GeometricCorrespondences
open scoped TensorProduct

noncomputable section

private theorem pullback_externalCup_natural
    {X X' Y Y' Z Z' : TopCat.{0}} (f : Z ⟶ X) (g : Z ⟶ Y)
    (f' : Z' ⟶ X') (g' : Z' ⟶ Y') (h : Z' ⟶ Z) (u : X' ⟶ X) (v : Y' ⟶ Y)
    (hu : h ≫ f = f' ≫ u) (hv : h ≫ g = g' ≫ v) (p q : ℕ)
    (z : Betti X p ⊗[ℚ] Betti Y q) :
    singularCohomologyPullback (ModuleCat.of ℚ ℚ) h (p + q) (externalCup f g p q z) =
      externalCup f' g' p q (TensorProduct.map (singularCohomologyPullback (ModuleCat.of ℚ ℚ) u p).hom
        (singularCohomologyPullback (ModuleCat.of ℚ ℚ) v q).hom z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, externalCup_tmul,
      Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback]
    have eq₁ := congrArg (fun k => singularCohomologyPullback (ModuleCat.of ℚ ℚ) k p) hu
    have eq₂ := congrArg (fun k => singularCohomologyPullback (ModuleCat.of ℚ ℚ) k q) hv
    rw [singularCohomologyPullback_comp, singularCohomologyPullback_comp] at eq₁ eq₂
    exact congrArg₂ (fun c d => Products.CupCohomology.singularCohomologyCup Z' p q c d)
      (ConcreteCategory.congr_hom eq₁ a) (ConcreteCategory.congr_hom eq₂ b)

private abbrev pointSpaces := ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor

/-- The mixed external cup into the actual geometric product. -/
def mixedExternal (A B : AbelianVariety) :
    A.variety.rationalCohomology 1 ⊗[ℚ] B.variety.rationalCohomology 1 →ₗ[ℚ]
      (abelianProduct A B).variety.rationalCohomology 2 :=
  externalCup (pointSpaces.map (fst A.toOver B.toOver)) (pointSpaces.map (snd A.toOver B.toOver)) 1 1

private abbrev pointSpace (A : AbelianVariety) := Betti.Scheme.schemePointSpace A.toOver

private def pairPoints (A B : AbelianVariety) : TopCat.of (pointSpace A × pointSpace B) ⟶ pointSpace (abelianProduct A B) :=
  let e := AbelianVariety.AnalyticGroup.Constructions.ExteriorCohomology.schemePointProductHomeomorph A.toOver B.toOver
  TopCat.ofHom ⟨e.symm, e.symm.continuous⟩

private theorem homology_finite (A : AbelianVariety) (n : ℕ) :
    FiniteDimensional ℚ ((Cohomology.Singular.Evaluation.singularScalarChains (R := ℚ) (pointSpace A)).homology n) := by
  let : FiniteDimensional ℚ (A.variety.rationalCohomology n) :=
    Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness.integralProjective_cohomology_finite A.variety n
  exact Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness.finite_homology_of_finite_cohomology (pointSpace A) n

/-- The `(1,1)` Künneth projection on the actual product. -/
def mixedKunnethProjection (A B : AbelianVariety) :
    (abelianProduct A B).variety.rationalCohomology 2 →ₗ[ℚ]
      A.variety.rationalCohomology 1 ⊗[ℚ] B.variety.rationalCohomology 1 := by
  letI := homology_finite A
  letI := homology_finite B
  exact (ExternalKunneth.projection (pointSpace A) (pointSpace B) 1 1).comp
    (singularCohomologyPullback (ModuleCat.of ℚ ℚ) (pairPoints A B) 2).hom

theorem mixedKunnethProjection_externalCup (A B : AbelianVariety)
    (z : A.variety.rationalCohomology 1 ⊗[ℚ] B.variety.rationalCohomology 1) :
    mixedKunnethProjection A B (mixedExternal A B z) = z := by
  let := homology_finite A
  let := homology_finite B
  let f : (abelianProduct A B).toOver ⟶ A.toOver := fst A.toOver B.toOver
  let g : (abelianProduct A B).toOver ⟶ B.toOver := snd A.toOver B.toOver
  have h₁ : pairPoints A B ≫ pointSpaces.map f = TopCat.prodFst ≫ 𝟙 (pointSpace A) := by
    apply TopCat.ext
    intro x
    exact lift_fst x.1 x.2
  have h₂ : pairPoints A B ≫ pointSpaces.map g = TopCat.prodSnd ≫ 𝟙 (pointSpace B) := by
    apply TopCat.ext
    intro x
    exact lift_snd x.1 x.2
  have h := pullback_externalCup_natural _ _ _ _ _ _ _ h₁ h₂ 1 1 z
  simp only [singularCohomologyPullback_id, ModuleCat.hom_id, TensorProduct.map_id, LinearMap.id_apply] at h
  dsimp only [mixedKunnethProjection, LinearMap.comp_apply]
  change ExternalKunneth.projection _ _ 1 1
    (singularCohomologyPullback (ModuleCat.of ℚ ℚ) (pairPoints A B) 2 (mixedExternal A B z)) = z
  exact (congrArg (ExternalKunneth.projection (pointSpace A) (pointSpace B) 1 1) h).trans
    (ExternalKunneth.projection_externalCup (pointSpace A) (pointSpace B) 1 1 z)

theorem mixedExternal_injective (A B : AbelianVariety) : Function.Injective (mixedExternal A B) :=
  Function.LeftInverse.injective (mixedKunnethProjection_externalCup A B)

private def twistLeft (A B : AbelianVariety) (f : A.toOver ⟶ A.toOver) :
    (abelianProduct A B).toOver ⟶ (abelianProduct A B).toOver :=
  lift (fst A.toOver B.toOver ≫ f) (snd A.toOver B.toOver)

private theorem pullback_mixedExternal (A B : AbelianVariety) (f : A.toOver ⟶ A.toOver)
    (z : A.variety.rationalCohomology 1 ⊗[ℚ] B.variety.rationalCohomology 1) :
    evenPullback (twistLeft A B f) 1 (mixedExternal A B z) =
      mixedExternal A B (TensorProduct.map (AbelianVariety.h1Pullback f) LinearMap.id z) := by
  let f₁ : (abelianProduct A B).toOver ⟶ A.toOver := fst A.toOver B.toOver
  let f₂ : (abelianProduct A B).toOver ⟶ B.toOver := snd A.toOver B.toOver
  let k := twistLeft A B f
  have h₁ : pointSpaces.map k ≫ pointSpaces.map f₁ = pointSpaces.map f₁ ≫ pointSpaces.map f := by
    rw [← pointSpaces.map_comp, ← pointSpaces.map_comp]
    exact congrArg pointSpaces.map (lift_fst _ _)
  have h₂ : pointSpaces.map k ≫ pointSpaces.map f₂ = pointSpaces.map f₂ ≫ pointSpaces.map (𝟙 B.toOver) := by
    rw [← pointSpaces.map_comp, ← pointSpaces.map_comp, Category.comp_id]
    exact congrArg pointSpaces.map (lift_snd _ _)
  have he := pullback_externalCup_natural _ _ _ _ _ _ _ h₁ h₂ 1 1 z
  change evenPullback k 1 (mixedExternal A B z) =
    mixedExternal A B (TensorProduct.map (AbelianVariety.h1Pullback f)
      (AbelianVariety.h1Pullback (𝟙 B.toOver)) z) at he
  rw [h1Pullback_id] at he
  exact he

/-- Applying a rational endomorphism to the first factor of an algebraic
mixed tensor produces another genuine divisor class. -/
theorem rationalEnd_twists_mixedDivisor (A B : AbelianVariety)
    (z : A.variety.rationalCohomology 1 ⊗[ℚ] B.variety.rationalCohomology 1)
    (hz : mixedExternal A B z ∈ (abelianProduct A B).variety.geometricAlgebraicClasses 1)
    (e : RationalGroupEnd A) :
    mixedExternal A B (TensorProduct.map (MulOpposite.unop (rationalGroupEndH1 A e)) LinearMap.id z) ∈
      (abelianProduct A B).variety.geometricAlgebraicClasses 1 := by
  let F : (ℚ ⊗[ℤ] GroupEnd A) →ₐ[ℚ] (H1End A)ᵐᵒᵖ := rationalGroupEndH1 A
  change mixedExternal A B (TensorProduct.map (MulOpposite.unop (F e)) LinearMap.id z) ∈ _
  induction e using TensorProduct.inductionOn with
  | add e f he hf =>
    rw [map_add, MulOpposite.unop_add, TensorProduct.map_add_left, LinearMap.add_apply, map_add]
    exact Submodule.add_mem _ he hf
  | tmul q f =>
    change mixedExternal A B (TensorProduct.map (MulOpposite.unop
      (rationalGroupEndH1 A (q ⊗ₜ[ℤ] f))) LinearMap.id z) ∈ _
    rw [rationalGroupEndH1_tmul]
    change mixedExternal A B (TensorProduct.map
      (q • AbelianVariety.h1Pullback (GroupEndomorphism.toHom A.toOver f)) LinearMap.id z) ∈ _
    rw [TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul, ← pullback_mixedExternal]
    exact Submodule.smul_mem _ q (evenPullback_preserves_algebraic _ 1 _ hz)

/-- A splitting-field linear combination of twisted divisors is represented
by a cycle with coefficients in that field. -/
theorem coefficientEndSum_twists_mixedDivisor (A B : AbelianVariety)
    (z : A.variety.rationalCohomology 1 ⊗[ℚ] B.variety.rationalCohomology 1)
    (hz : mixedExternal A B z ∈ (abelianProduct A B).variety.geometricAlgebraicClasses 1)
    (K : Type*) [Field K] [Algebra ℚ K] {ι : Type*} [Fintype ι]
    (w : ι → K) (e : ι → RationalGroupEnd A) :
    ∑ i, w i ⊗ₜ[ℚ] mixedExternal A B
      (TensorProduct.map (MulOpposite.unop (rationalGroupEndH1 A (e i))) LinearMap.id z) ∈
      coefficientCycleClasses K (abelianProduct A B).variety 1 := by
  apply Submodule.sum_mem
  intro i _
  obtain ⟨D, hD⟩ := rationalEnd_twists_mixedDivisor A B z hz (e i)
  refine ⟨w i ⊗ₜ[ℚ] D, ?_⟩
  rw [LinearMap.baseChange_tmul,
    CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric, hD]

/-- The coefficients for the projector at an embedding are the evaluations
of a basis, while the endomorphisms are the actions of the trace-dual basis. -/
theorem fieldEmbeddingTwist_mixedDivisor (A B : AbelianVariety)
    (z : A.variety.rationalCohomology 1 ⊗[ℚ] B.variety.rationalCohomology 1)
    (hz : mixedExternal A B z ∈ (abelianProduct A B).variety.geometricAlgebraicClasses 1)
    {E K : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [Algebra.IsSeparable ℚ E]
    [Field K] [Algebra ℚ K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ E) (σ : E →ₐ[ℚ] K) (e : E →ₐ[ℚ] RationalGroupEnd A) :
    ∑ i, σ (b i) ⊗ₜ[ℚ] mixedExternal A B
      (TensorProduct.map (MulOpposite.unop (rationalGroupEndH1 A (e (b.traceDual i)))) LinearMap.id z) ∈
      coefficientCycleClasses K (abelianProduct A B).variety 1 :=
  coefficientEndSum_twists_mixedDivisor A B z hz K (fun i => σ (b i)) (fun i => e (b.traceDual i))

#print axioms rationalEnd_twists_mixedDivisor
#print axioms fieldEmbeddingTwist_mixedDivisor
#print axioms mixedKunnethProjection_externalCup

end

end Mumford.PairingEndomorphismTwists
