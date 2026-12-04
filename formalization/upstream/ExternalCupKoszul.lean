import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular
import OAI.AlgebraicTopology.Products.CupGradedCommutativity

/-!
# The signed square of a mixed class in actual Betti cohomology

Given the two projections to the factors, their cup pullbacks give an
external product on rational singular cohomology. For two mixed classes,
reordering the degree-one factors gives the sign `−1`. The formula here
applies to the cup product on any pair of pullback maps.
-/

namespace Mumford.ExternalCupKoszul

noncomputable section

open CategoryTheory OAI.AlgebraicTopology
open Products.CupCohomology Products.CupCohomologyAlgebra
open Cohomology.Singular.Functor
open scoped TensorProduct

abbrev Betti (X : TopCat.{0}) (n : ℕ) :=
  Cohomology.Singular.Basic.singularCohomology (ModuleCat.of ℚ ℚ) X n

noncomputable def externalCup {X Y Z : TopCat.{0}} (f : Z ⟶ X) (g : Z ⟶ Y) (p q : ℕ) :
    Betti X p ⊗[ℚ] Betti Y q →ₗ[ℚ] Betti Z (p + q) :=
  TensorProduct.lift (((singularCohomologyCup Z p q).comp
    (singularCohomologyPullback (ModuleCat.of ℚ ℚ) f p).hom).compl₂
      (singularCohomologyPullback (ModuleCat.of ℚ ℚ) g q).hom)

@[simp] theorem externalCup_tmul {X Y Z : TopCat.{0}} (f : Z ⟶ X) (g : Z ⟶ Y) (p q : ℕ)
    (a : Betti X p) (b : Betti Y q) :
    externalCup f g p q (a ⊗ₜ[ℚ] b) = singularCohomologyCup Z p q
      (singularCohomologyPullback (ModuleCat.of ℚ ℚ) f p a)
      (singularCohomologyPullback (ModuleCat.of ℚ ℚ) g q b) := by
  rfl

/-- Pullback of an external cup product composes its two projection maps. -/
theorem externalCup_pullback {X Y Z W : TopCat.{0}} (f : Z ⟶ X) (g : Z ⟶ Y) (u : W ⟶ Z)
    (p q : ℕ) (z : Betti X p ⊗[ℚ] Betti Y q) :
    singularCohomologyPullback (ModuleCat.of ℚ ℚ) u (p + q) (externalCup f g p q z) =
      externalCup (u ≫ f) (u ≫ g) p q z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [externalCup_tmul, externalCup_tmul,
      Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback,
      singularCohomologyPullback_comp, singularCohomologyPullback_comp]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem cup_assoc_111 (X : TopCat.{0}) (a b c : Betti X 1) :
    singularCohomologyCup X 2 1 (singularCohomologyCup X 1 1 a b) c =
      singularCohomologyCup X 1 2 a (singularCohomologyCup X 1 1 b c) :=
  cohomologyCup_assoc (TopCat.toSSet.obj X) (p := 1) (q := 1) (r := 1) a b c

private theorem cup_assoc_112 (X : TopCat.{0}) (a b : Betti X 1) (c : Betti X 2) :
    singularCohomologyCup X 2 2 (singularCohomologyCup X 1 1 a b) c =
      singularCohomologyCup X 1 3 a (singularCohomologyCup X 1 2 b c) :=
  cohomologyCup_assoc (TopCat.toSSet.obj X) (p := 1) (q := 1) (r := 2) a b c

private theorem cup_swap_11 (X : TopCat.{0}) (a b : Betti X 1) :
    singularCohomologyCup X 1 1 a b = -singularCohomologyCup X 1 1 b a := by
  have h := Products.CupGradedCommutativity.singularCohomologyCup_graded_comm X (p := 1) (q := 1) a b
  change singularCohomologyCup X 1 1 a b = (-1 : ℚ) ^ (1 * 1) • singularCohomologyCup X 1 1 b a at h
  simpa only [Nat.mul_one, pow_one, neg_one_smul] using h

/-- The two degree-one factors in the middle give the Koszul sign. -/
theorem cup_external_11_mul_external_11 {X Y Z : TopCat.{0}} (f : Z ⟶ X) (g : Z ⟶ Y)
    (a c : Betti X 1) (b d : Betti Y 1) :
    singularCohomologyCup Z 2 2 (externalCup f g 1 1 (a ⊗ₜ[ℚ] b))
      (externalCup f g 1 1 (c ⊗ₜ[ℚ] d)) =
        -externalCup f g 2 2 ((singularCohomologyCup X 1 1 a c) ⊗ₜ[ℚ]
          singularCohomologyCup Y 1 1 b d) := by
  let A := singularCohomologyPullback (ModuleCat.of ℚ ℚ) f 1 a
  let B := singularCohomologyPullback (ModuleCat.of ℚ ℚ) g 1 b
  let C := singularCohomologyPullback (ModuleCat.of ℚ ℚ) f 1 c
  let D := singularCohomologyPullback (ModuleCat.of ℚ ℚ) g 1 d
  have hf : singularCohomologyPullback (ModuleCat.of ℚ ℚ) f 2 (singularCohomologyCup X 1 1 a c) =
      singularCohomologyCup Z 1 1 A C :=
    Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback f 1 1 a c
  have hg : singularCohomologyPullback (ModuleCat.of ℚ ℚ) g 2 (singularCohomologyCup Y 1 1 b d) =
      singularCohomologyCup Z 1 1 B D :=
    Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback g 1 1 b d
  rw [externalCup_tmul, externalCup_tmul, externalCup_tmul, hf, hg]
  change singularCohomologyCup Z 2 2 (singularCohomologyCup Z 1 1 A B)
      (singularCohomologyCup Z 1 1 C D) =
    -singularCohomologyCup Z 2 2 (singularCohomologyCup Z 1 1 A C)
      (singularCohomologyCup Z 1 1 B D)
  rw [cup_assoc_112 Z A B _, ← cup_assoc_111 Z B C D, cup_swap_11 Z B C,
    map_neg, LinearMap.neg_apply, map_neg, cup_assoc_111 Z C B D, ← cup_assoc_112 Z A C _]

/-- This is the actual cup square of a finite linear combination of mixed
external products, expressed as a single external product of a tensor in
`H²(X) ⊗ H²(Y)`. -/
theorem cup_square_weighted_external_11 {X Y Z : TopCat.{0}} (f : Z ⟶ X) (g : Z ⟶ Y)
    {ι : Type*} [Fintype ι] (weights : ι → ℚ) (a : ι → Betti X 1) (b : ι → Betti Y 1) :
    let P := ∑ i, weights i • externalCup f g 1 1 (a i ⊗ₜ[ℚ] b i)
    singularCohomologyCup Z 2 2 P P = externalCup f g 2 2
      (-∑ i, ∑ j, (weights i * weights j) •
        (singularCohomologyCup X 1 1 (a i) (a j) ⊗ₜ[ℚ]
          singularCohomologyCup Y 1 1 (b i) (b j))) := by
  dsimp only
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    cup_external_11_mul_external_11, smul_neg, smul_smul, map_neg, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

#print axioms cup_external_11_mul_external_11
#print axioms cup_square_weighted_external_11
#print axioms externalCup_pullback

end

end Mumford.ExternalCupKoszul
