import MumfordUpstream.GaussianSingularDescent

/-! Descent on the odd eigenspace for the actual Gaussian covering sign. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open CategoryTheory
open Mumford.Cubic
open MumfordUpstream.GaussianWeierstrassPointQuotient
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Functor

noncomputable section

set_option maxHeartbeats 220000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :=
  (singularCohomologyPullback Q f n).hom

private theorem pull_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a : H Z n) :
    pull f n (pull g n a) = pull (f ≫ g) n a :=
  (ConcreteCategory.congr_hom (singularCohomologyPullback_comp Q f g n) a).symm

private theorem pull_id (X : TopCat.{0}) (n : ℕ) (a : H X n) : pull (𝟙 X) n a = a :=
  ConcreteCategory.congr_hom (singularCohomologyPullback_id Q X n) a

variable (p : IncidenceIndex → ℂ)

private abbrev S := gaussianOrderedTop p
private abbrev W := gaussianWeierstrassTop p
private abbrev q := gaussianWeierstrassTopMap p
private abbrev τ : W p ⟶ W p := schemeComplexPointsFunctor.map (gaussianWeierstrassOddOpen p)
private abbrev ι : S p ⟶ S p := TopCat.ofHom ⟨gaussianOrderedOdd p, (gaussianOrderedOdd p).continuous⟩

private theorem τ_sq : τ p ≫ τ p = 𝟙 _ := by
  change schemeComplexPointsFunctor.map (gaussianWeierstrassOddOpen p) ≫
    schemeComplexPointsFunctor.map (gaussianWeierstrassOddOpen p) =
      𝟙 _
  rw [← schemeComplexPointsFunctor.map_comp, gaussianWeierstrassOddOpen_sq, schemeComplexPointsFunctor.map_id]

private theorem τ_comp : q p ≫ τ p = ι p ≫ q p := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  exact gaussianWeierstrassOddOpen_equivariant p

/-- An odd, rotation-invariant rational class on the full Gaussian
ordered chart has an odd descendant on its actual finite quotient. -/
theorem exists_gaussianOddSingularPullback (hp : Function.Injective p) (n : ℕ)
    (a : H (S p) n)
    (ha : ∀ g : OrderedRotations, pull (TopCat.ofHom (gaussianRotation p g)) n a = a)
    (hodd : pull (ι p) n a = -a) :
    ∃ b : H (W p) n, pull (q p) n b = a ∧ pull (τ p) n b = -b := by
  obtain ⟨b, hb⟩ := exists_gaussianSingularPullback_of_invariant p hp n a ha
  let D := pull (τ p) n
  let C := pull (q p) n
  let b₀ := (2 : ℚ)⁻¹ • (b - D b)
  have hD : D (D b) = b := by
    change pull (τ p) n (pull (τ p) n b) = b
    rw [pull_comp, τ_sq, pull_id]
  have hC : C (D b) = -a := by
    change pull (q p) n (pull (τ p) n b) = -a
    rw [pull_comp, τ_comp, ← pull_comp (ι p) (q p), hb, hodd]
  refine ⟨b₀, ?_, ?_⟩
  · change C ((2 : ℚ)⁻¹ • (b - D b)) = a
    rw [map_smul, map_sub, show C b = a from hb, hC, sub_neg_eq_add, ← two_smul ℚ a,
      smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_smul]
  · change D ((2 : ℚ)⁻¹ • (b - D b)) = -((2 : ℚ)⁻¹ • (b - D b))
    simp only [map_smul, map_sub, hD, ← smul_neg, neg_sub]

#print axioms exists_gaussianOddSingularPullback

end

end MumfordUpstream.GaussianWeierstrassScheme
