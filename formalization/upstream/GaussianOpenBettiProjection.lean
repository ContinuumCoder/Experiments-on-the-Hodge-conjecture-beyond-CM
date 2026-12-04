import MumfordUpstream.GaussianWeierstrassOddOpen

/-! The rotation average and the odd operator on actual ordinary
rational Betti cohomology are compatible with pullback on the marked chart. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open CategoryTheory
open Mumford.Cubic MumfordUpstream.GaussianWeierstrassPointQuotient
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Functor
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) : H Y n →ₗ[ℚ] H X n :=
  (singularCohomologyPullback Q f n).hom

private theorem pull_apply_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : H Z n) :
    pull f n (pull g n x) = pull (f ≫ g) n x :=
  (ConcreteCategory.congr_hom (singularCohomologyPullback_comp Q f g n) x).symm

variable (p : IncidenceIndex → ℂ)

private abbrev S := gaussianOrderedTop p
private abbrev W := gaussianWeierstrassTop p
private abbrev q := gaussianWeierstrassTopMap p
private abbrev rotation (g : OrderedRotations) : S p ⟶ S p := TopCat.ofHom (gaussianRotation p g)
private abbrev sourceSign : S p ⟶ S p :=
  TopCat.ofHom ⟨gaussianOrderedOdd p, (gaussianOrderedOdd p).continuous⟩
private abbrev targetSign : W p ⟶ W p := schemeComplexPointsFunctor.map (gaussianWeierstrassOddOpen p)

private theorem rotation_over_quotient (g : OrderedRotations) : rotation p g ≫ q p = q p := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  exact gaussianRotation_descends p g

private theorem sign_over_quotient : q p ≫ targetSign p = sourceSign p ≫ q p := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  exact gaussianWeierstrassOddOpen_equivariant p

/-- The actual rotation average on rational singular cohomology of the
ordered chart. It counts the rotations with their stabilizer multiplicities. -/
def gaussianOpenBettiAverage (n : ℕ) : Module.End ℚ (H (S p) n) :=
  (1536 : ℚ)⁻¹ • ∑ g : OrderedRotations, pull (rotation p g) n

theorem gaussianOpenBettiAverage_invariant (n : ℕ) (g : OrderedRotations) (a : H (S p) n) :
    pull (rotation p g) n (gaussianOpenBettiAverage p n a) = gaussianOpenBettiAverage p n a := by
  simp only [gaussianOpenBettiAverage, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    pull_apply_comp]
  apply congrArg (fun x : H (S p) n => (1536 : ℚ)⁻¹ • x)
  refine Fintype.sum_bijective (translateRotation g) (translateRotation g).bijective
    (fun k => pull (rotation p g ≫ rotation p k) n a) (fun k => pull (rotation p k) n a) ?_
  intro k
  have he : rotation p g ≫ rotation p k = rotation p (translateRotation g k) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    exact gaussianRotation_translate p g k
  rw [he]

private theorem gaussianOpenBettiAverage_of_invariant (n : ℕ) (a : H (S p) n)
    (ha : ∀ g, pull (rotation p g) n a = a) : gaussianOpenBettiAverage p n a = a := by
  simp only [gaussianOpenBettiAverage, LinearMap.smul_apply, LinearMap.sum_apply, ha, Finset.sum_const,
    Finset.card_univ, orderedRotations_card, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  norm_num

theorem gaussianOpenBettiAverage_pullback (n : ℕ) (a : H (W p) n) :
    gaussianOpenBettiAverage p n (pull (q p) n a) = pull (q p) n a := by
  apply gaussianOpenBettiAverage_of_invariant p n
  intro g
  rw [pull_apply_comp, rotation_over_quotient]

private def signPart {X : TopCat.{0}} (τ : X ⟶ X) (n : ℕ) : Module.End ℚ (H X n) :=
  (2 : ℚ)⁻¹ • (LinearMap.id - pull τ n)

/-- The rational projector obtained from the rotation average and the
odd auxiliary elliptic involution on the ordered chart. -/
def gaussianOpenBettiOddAverage (n : ℕ) : Module.End ℚ (H (S p) n) :=
  (signPart (sourceSign p) n).comp (gaussianOpenBettiAverage p n)

/-- Pullback from the actual Weierstrass chart intertwines its odd sign
with the odd invariant operator on the ordered product. -/
theorem gaussianOpenBettiOddAverage_pullback (n : ℕ) (a : H (W p) n) :
    gaussianOpenBettiOddAverage p n (pull (q p) n a) =
      pull (q p) n (signPart (targetSign p) n a) := by
  simp only [gaussianOpenBettiOddAverage, LinearMap.comp_apply, gaussianOpenBettiAverage_pullback,
    signPart, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub,
    pull_apply_comp, sign_over_quotient]

#print axioms gaussianOpenBettiAverage_invariant
#print axioms gaussianOpenBettiAverage_pullback
#print axioms gaussianOpenBettiOddAverage_pullback

end

end MumfordUpstream.GaussianWeierstrassScheme
