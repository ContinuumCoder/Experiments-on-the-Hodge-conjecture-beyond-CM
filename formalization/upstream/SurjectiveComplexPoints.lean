import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Surjective maps of finite type over the algebraically closed
complex field lift actual complex points. -/

namespace MumfordUpstream.SurjectiveComplexPoints

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

theorem schemeComplexPoints_map_surjective
    {A B : Over ProjectiveSpace.complexBase} (f : A ⟶ B) [LocallyOfFiniteType f.left]
    (hf : Function.Surjective f.left) : Function.Surjective (schemeComplexPoints.map f) := by
  intro s
  let F := pullback f.left s.left
  let a := pullback.fst f.left s.left
  let b : F ⟶ Spec (.of ℂ) := pullback.snd f.left s.left
  obtain ⟨p, hp⟩ : ∃ p : F, b p = (⊥ : PrimeSpectrum ℂ) := by
    change (⊥ : PrimeSpectrum ℂ) ∈ range b
    rw [show range b = s.left ⁻¹' range f.left from Scheme.Pullback.range_snd f.left s.left]
    exact hf _
  let _ : Nonempty F := ⟨p⟩
  let _ : LocallyOfFiniteType b := inferInstanceAs (LocallyOfFiniteType (pullback.snd f.left s.left))
  let _ : JacobsonSpace F := LocallyOfFiniteType.jacobsonSpace b
  have hD : Dense (closedPoints F) := dense_iff_closure_eq.mpr closure_closedPoints
  obtain ⟨z, hz⟩ := hD.nonempty
  let u := pointOfClosedPoint b z hz
  have hu : u ≫ b = 𝟙 _ := pointOfClosedPoint_comp b z hz
  have ha : a ≫ A.hom = b := by
    calc
      a ≫ A.hom = (a ≫ f.left) ≫ B.hom := by rw [Category.assoc, f.w]
      _ = (b ≫ s.left) ≫ B.hom := by rw [pullback.condition]
      _ = b := by rw [Category.assoc, s.w]; exact Category.comp_id _
  let t : schemeComplexPoints A := Over.homMk (u ≫ a) (by
    change (u ≫ a) ≫ A.hom = 𝟙 (Spec (.of ℂ))
    rw [Category.assoc, ha, hu])
  refine ⟨t, ?_⟩
  apply Over.OverMorphism.ext
  change (u ≫ a) ≫ f.left = s.left
  rw [Category.assoc, pullback.condition, ← Category.assoc, hu, Category.id_comp]

/-- A proper morphism over `ℂ` whose image contains a dense subset is
surjective on complex points. -/
theorem schemeComplexPoints_map_surjective_of_denseRange
    {A B : Over ProjectiveSpace.complexBase} (f : A ⟶ B) [IsProper f.left]
    (h : DenseRange f.left) : Function.Surjective (schemeComplexPoints.map f) := by
  apply schemeComplexPoints_map_surjective f
  have hc : IsClosed (range f.left) := by
    rw [← image_univ]
    exact f.left.isClosedMap (univ : Set A.left) isClosed_univ
  exact range_eq_univ.mp (hc.closure_eq ▸ h.closure_eq)

#print axioms schemeComplexPoints_map_surjective
#print axioms schemeComplexPoints_map_surjective_of_denseRange

end

end MumfordUpstream.SurjectiveComplexPoints
