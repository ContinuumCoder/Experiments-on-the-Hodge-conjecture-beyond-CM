import MumfordUpstream.ExternalKunneth
import OAI.AlgebraicGeometry.ComplexMultiplication.HomBaseChange

/-! # Extension of the mixed Künneth cup product to the splitting field -/

namespace Mumford.MixedKunnethCoefficientCup

open OAI.AlgebraicGeometry.ComplexMultiplication.HomBaseChange.CM
open OAI.AlgebraicTopology Products.CupCohomology
open Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

variable (K : Type*) [Field K] [Algebra ℚ K]

private def extendCup {U V W : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f : U →ₗ[ℚ] V →ₗ[ℚ] W) :
    (K ⊗[ℚ] U) →ₗ[K] (K ⊗[ℚ] V) →ₗ[K] K ⊗[ℚ] W :=
  (homBaseChange K V W).comp (f.baseChange K)

@[simp] private theorem extendCup_tmul {U V W : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f : U →ₗ[ℚ] V →ₗ[ℚ] W) (s t : K) (u : U) (v : V) :
    extendCup K f (s ⊗ₜ[ℚ] u) (t ⊗ₜ[ℚ] v) = (s * t) ⊗ₜ[ℚ] f u v := by
  simp [extendCup, homBaseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]

def coefficientBettiCup (X : TopCat.{0}) (p q : ℕ) :
    (K ⊗[ℚ] Betti X p) →ₗ[K] (K ⊗[ℚ] Betti X q) →ₗ[K] K ⊗[ℚ] Betti X (p + q) :=
  extendCup K (singularCohomologyCup X p q)

@[simp] theorem coefficientBettiCup_tmul (X : TopCat.{0}) (p q : ℕ)
    (s t : K) (u : Betti X p) (v : Betti X q) :
    coefficientBettiCup K X p q (s ⊗ₜ[ℚ] u) (t ⊗ₜ[ℚ] v) =
      (s * t) ⊗ₜ[ℚ] singularCohomologyCup X p q u v :=
  extendCup_tmul K _ s t u v

variable (X Y : TopCat.{0})
  [∀ n, FiniteDimensional ℚ ((Cohomology.Singular.Evaluation.singularScalarChains (R := ℚ) X).homology n)]
  [∀ n, FiniteDimensional ℚ ((Cohomology.Singular.Evaluation.singularScalarChains (R := ℚ) Y).homology n)]

private abbrev M := Betti X 1 ⊗[ℚ] Betti Y 1
private abbrev T := Betti X 2 ⊗[ℚ] Betti Y 2
private abbrev Z := TopCat.of (X × Y)
private abbrev ext (p q : ℕ) :=
  externalCup (TopCat.prodFst : Z X Y ⟶ X) TopCat.prodSnd p q
private abbrev p22 := ExternalKunneth.projection X Y 2 2

/-- The middle component of the actual cup of two mixed Betti classes. -/
def mixedKunnethProduct : M X Y →ₗ[ℚ] M X Y →ₗ[ℚ] T X Y :=
  ((((singularCohomologyCup (Z X Y) 2 2).comp (ext X Y 1 1)).compl₂ (ext X Y 1 1)).compr₂ (p22 X Y))

theorem mixedKunnethProduct_tmul (a c : Betti X 1) (b d : Betti Y 1) :
    mixedKunnethProduct X Y (a ⊗ₜ[ℚ] b) (c ⊗ₜ[ℚ] d) =
      -(singularCohomologyCup X 1 1 a c ⊗ₜ[ℚ] singularCohomologyCup Y 1 1 b d) := by
  change p22 X Y (singularCohomologyCup (Z X Y) 2 2 (ext X Y 1 1 (a ⊗ₜ[ℚ] b))
    (ext X Y 1 1 (c ⊗ₜ[ℚ] d))) = _
  rw [cup_external_11_mul_external_11, map_neg, ExternalKunneth.projection_externalCup]

private abbrev comparison (p : ℕ) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K (Betti X p) (Betti Y p)

/-- The middle rational cup product transported to the tensor of actual
Betti groups with splitting-field coefficients. -/
def coefficientMixedKunnethProduct :
    ((K ⊗[ℚ] Betti X 1) ⊗[K] (K ⊗[ℚ] Betti Y 1)) →ₗ[K]
      ((K ⊗[ℚ] Betti X 1) ⊗[K] (K ⊗[ℚ] Betti Y 1)) →ₗ[K]
      ((K ⊗[ℚ] Betti X 2) ⊗[K] (K ⊗[ℚ] Betti Y 2)) :=
  (((extendCup K (mixedKunnethProduct X Y)).comp (comparison K X Y 1).symm.toLinearMap).compl₂
    (comparison K X Y 1).symm.toLinearMap).compr₂ (comparison K X Y 2).toLinearMap

theorem coefficientMixedKunnethProduct_tmul (a c : K ⊗[ℚ] Betti X 1) (b d : K ⊗[ℚ] Betti Y 1) :
    coefficientMixedKunnethProduct K X Y (a ⊗ₜ[K] b) (c ⊗ₜ[K] d) =
      -(coefficientBettiCup K X 1 1 a c ⊗ₜ[K] coefficientBettiCup K Y 1 1 b d) := by
  induction a using TensorProduct.inductionOn with
  | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hu, hv] <;> abel
  | tmul s a =>
    induction b using TensorProduct.inductionOn with
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hu, hv] <;> abel
    | tmul t b =>
      induction c using TensorProduct.inductionOn with
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv] <;> abel
      | tmul u c =>
        induction d using TensorProduct.inductionOn with
        | add v w hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw] <;> abel
        | tmul v d =>
          simp only [coefficientMixedKunnethProduct, LinearMap.compr₂_apply, LinearMap.comp_apply,
            LinearMap.compl₂_apply, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
            extendCup_tmul, mixedKunnethProduct_tmul, TensorProduct.tmul_neg, map_neg,
            TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, coefficientBettiCup]
          have hright : (t * v) ⊗ₜ[ℚ] singularCohomologyCup Y 1 1 b d =
              (t * v) • ((1 : K) ⊗ₜ[ℚ] singularCohomologyCup Y 1 1 b d) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hright, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul]
          congr 1
          ring

theorem coefficientMixedKunnethProduct_of_rational (a b : M X Y) :
    coefficientMixedKunnethProduct K X Y (comparison K X Y 1 ((1 : K) ⊗ₜ[ℚ] a))
      (comparison K X Y 1 ((1 : K) ⊗ₜ[ℚ] b)) =
      comparison K X Y 2 ((1 : K) ⊗ₜ[ℚ] mixedKunnethProduct X Y a b) := by
  simp [coefficientMixedKunnethProduct]

#print axioms mixedKunnethProduct_tmul
#print axioms coefficientMixedKunnethProduct_tmul
#print axioms coefficientMixedKunnethProduct_of_rational

end

end Mumford.MixedKunnethCoefficientCup
