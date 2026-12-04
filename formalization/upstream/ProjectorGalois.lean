import Mumford.FactorGauge
import MumfordUpstream.ExternalCupKoszul
import OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent

/-!
# Galois permutation of the exceptional projector classes

The semilinear action on a split weight-one basis can permute the labels
and change each two-dimensional factor independently. The mixed
polarization cup class transforms by the product of the determinants, and
the degree-four projector classes by its square. The nonzero rational
polarization gives the normalization that cancels the multiplier.
-/

namespace Mumford.ProjectorGalois

noncomputable section

open CategoryTheory OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open Products.CupCohomology Mumford.Contractions Mumford.ExternalCupKoszul
open Mumford.FactorGauge
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Extend a rational bilinear map to the coefficient field. -/
def extendBilinear {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℚ U] [Module ℚ V] [Module ℚ W] (F : U →ₗ[ℚ] V →ₗ[ℚ] W) :
    (K ⊗[ℚ] U) →ₗ[K] (K ⊗[ℚ] V) →ₗ[K] K ⊗[ℚ] W :=
  TensorProduct.curry ((TensorProduct.lift F).baseChange K ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K U V).symm.toLinearMap)

private theorem extendBilinear_tmul {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℚ U] [Module ℚ V] [Module ℚ W] (F : U →ₗ[ℚ] V →ₗ[ℚ] W)
    (a b : K) (u : U) (v : V) :
    extendBilinear F (a ⊗ₜ[ℚ] u) (b ⊗ₜ[ℚ] v) = (a * b) ⊗ₜ[ℚ] F u v := by
  simp only [extendBilinear, TensorProduct.curry_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.baseChange_tmul,
    TensorProduct.lift.tmul]

private theorem extendBilinear_conjugate {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℚ U] [Module ℚ V] [Module ℚ W] (F : U →ₗ[ℚ] V →ₗ[ℚ] W) (g : K ≃ₐ[ℚ] K)
    (u : K ⊗[ℚ] U) (v : K ⊗[ℚ] V) :
    scalarConjugate ℚ K W g (extendBilinear F u v) =
      extendBilinear F (scalarConjugate ℚ K U g u) (scalarConjugate ℚ K V g v) := by
  induction u using TensorProduct.inductionOn with
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | tmul b y => simp only [extendBilinear_tmul, scalarConjugate_tmul, map_mul]
    | add x y hx hy => simp only [map_add, hx, hy]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private def leftWord (x : TripleIndex) : WeightOneWord := fun j => (pairAt x j).1
private def rightWord (x : TripleIndex) : WeightOneWord := fun j => (pairAt x j).2

private def pairWords : TripleIndex ≃ WeightOneWord × WeightOneWord where
  toFun x := (leftWord x, rightWord x)
  invFun p := (((p.1 0, p.2 0), (p.1 1, p.2 1)), (p.1 2, p.2 2))
  left_inv x := rfl
  right_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext <;> funext j <;> fin_cases j <;> rfl

private theorem gram_relabel (σ : Equiv.Perm (Fin 3)) (x y : TripleIndex) :
    productGram (relabel σ x) (relabel σ y) = productGram x y := by
  let e (b : Bool) : Plane ℚ := if b then (0, 1) else (1, 0)
  let G (a b : PairIndex) : ℚ := omega (e a.1) (e b.1) * omega (e a.2) (e b.2)
  have h (v w : TripleIndex) : productGram v w = ∏ j, G (pairAt v j) (pairAt w j) := by
    rw [Fin.prod_univ_three]
    rfl
  simp only [h, pairAt_relabel]
  exact Fintype.prod_equiv σ _ _ fun _ => rfl

private theorem polarization_lowered_projector_relabel (σ : Equiv.Perm (Fin 3))
    (i : Fin 3) (x y : TripleIndex) :
    (productGram * exceptionalProjector i) (relabel σ x) (relabel σ y) =
      (productGram * exceptionalProjector (σ i)) x y := by
  simp only [Matrix.mul_apply]
  refine (Fintype.sum_equiv (labelPerm σ) _ _ fun z => ?_).symm
  change _ = productGram (relabel σ x) (relabel σ z) *
    exceptionalProjector i (relabel σ z) (relabel σ y)
  rw [gram_relabel, exceptional_projector_relabel]

private def cupTwoWord {X : TopCat.{0}} (b : WeightOneWord → K ⊗[ℚ] Betti X 1) (x : TripleIndex) :
    K ⊗[ℚ] Betti X 2 :=
  extendBilinear (singularCohomologyCup (R := ℚ) X 1 1) (b (leftWord x)) (b (rightWord x))

private def cupWord {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1) (x y : TripleIndex) : K ⊗[ℚ] Betti Z 4 :=
  extendBilinear (TensorProduct.curry (externalCup f g 2 2)) (cupTwoWord b x) (cupTwoWord b y)

/-- The class of the exceptional projector in the given split basis,
using the product Gram matrix to lower its first index. -/
def projectorCupClass {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1) (i : Fin 3) : K ⊗[ℚ] Betti Z 4 :=
  ∑ x : TripleIndex, ∑ y : TripleIndex,
    algebraMap ℚ K ((productGram * exceptionalProjector i) x y) • cupWord f g b x y

/-- In the pair of slots of each factor, the projector class is the sum of
the external products of the two cup words with the lowered coefficients. -/
theorem projectorCupClass_coordinates {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1) (i : Fin 3) :
    projectorCupClass f g b i =
      let w (x : TripleIndex) (j : Fin 2) := b (fun l => (![ (pairAt x l).1, (pairAt x l).2 ] : Fin 2 → Bool) j)
      let c := extendBilinear (singularCohomologyCup (R := ℚ) X 1 1)
      let e := extendBilinear (TensorProduct.curry (externalCup f g 2 2))
      ∑ x : TripleIndex, ∑ y : TripleIndex,
        algebraMap ℚ K ((productGram * exceptionalProjector i) x y) •
          e (c (w x 0) (w x 1)) (c (w y 0) (w y 1)) := rfl

private theorem projectorCupClass_conjugate_to {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b d : WeightOneWord → K ⊗[ℚ] Betti X 1) (τ : K ≃ₐ[ℚ] K) (σ : Equiv.Perm (Fin 3))
    (hword : ∀ w, scalarConjugate ℚ K (Betti X 1) τ (b w) = d (w ∘ σ.symm)) (i : Fin 3) :
    scalarConjugate ℚ K (Betti Z 4) τ (projectorCupClass f g b i) =
      projectorCupClass f g d (σ i) := by
  have hleft (x : TripleIndex) : leftWord (relabel σ x) ∘ σ.symm = leftWord x := by
    funext j
    simp only [Function.comp_apply, leftWord, pairAt_relabel, Equiv.apply_symm_apply]
  have hright (x : TripleIndex) : rightWord (relabel σ x) ∘ σ.symm = rightWord x := by
    funext j
    simp only [Function.comp_apply, rightWord, pairAt_relabel, Equiv.apply_symm_apply]
  have hcup (x y : TripleIndex) :
      scalarConjugate ℚ K (Betti Z 4) τ (cupWord f g b (relabel σ x) (relabel σ y)) =
        cupWord f g d x y := by
    simp only [cupWord, cupTwoWord, extendBilinear_conjugate, hword, hleft, hright]
  simp only [projectorCupClass, map_sum, scalarConjugate_smul, AlgEquiv.commutes]
  symm
  refine Fintype.sum_equiv (labelPerm σ) _ _ fun x => ?_
  refine Fintype.sum_equiv (labelPerm σ) _ _ fun y => ?_
  change _ = algebraMap ℚ K ((productGram * exceptionalProjector i)
    (relabel σ x) (relabel σ y)) • scalarConjugate ℚ K (Betti Z 4) τ
      (cupWord f g b (relabel σ x) (relabel σ y))
  rw [hcup, polarization_lowered_projector_relabel]

/-- The exact semilinear comparison of the split degree-one basis forces
the actual scalar conjugations to permute the degree-four projector classes. -/
theorem projectorCupClass_conjugate {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1) (τ : K ≃ₐ[ℚ] K) (σ : Equiv.Perm (Fin 3))
    (hword : ∀ w, scalarConjugate ℚ K (Betti X 1) τ (b w) = b (w ∘ σ.symm)) (i : Fin 3) :
    scalarConjugate ℚ K (Betti Z 4) τ (projectorCupClass f g b i) =
      projectorCupClass f g b (σ i) :=
  projectorCupClass_conjugate_to f g b b τ σ hword i

/-- A geometric comparison with the displayed polarized cup formula
inherits the permutation of the projectors. The common rational scalar
allows for the normalization of the exterior-square comparison. -/
theorem comparison_projectors_conjugate {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1)
    (compare : Matrix TripleIndex TripleIndex K →ₗ[K] K ⊗[ℚ] Betti Z 4)
    (c : ℚ) (hcomparison : ∀ i, compare (extendCoefficients (exceptionalProjector i)) =
      (algebraMap ℚ K c) • projectorCupClass f g b i)
    (τ : K ≃ₐ[ℚ] K) (σ : Equiv.Perm (Fin 3))
    (hword : ∀ w, scalarConjugate ℚ K (Betti X 1) τ (b w) = b (w ∘ σ.symm)) (i : Fin 3) :
    scalarConjugate ℚ K (Betti Z 4) τ (compare (extendCoefficients (exceptionalProjector i))) =
      compare (extendCoefficients (exceptionalProjector (σ i))) := by
  simp only [hcomparison, scalarConjugate_smul, AlgEquiv.commutes,
    projectorCupClass_conjugate f g b τ σ hword]

private theorem extendBilinear_sum {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℚ U] [Module ℚ V] [Module ℚ W] (F : U →ₗ[ℚ] V →ₗ[ℚ] W)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → K) (b : κ → K)
    (u : ι → K ⊗[ℚ] U) (v : κ → K ⊗[ℚ] V) :
    extendBilinear F (∑ i, a i • u i) (∑ j, b j • v j) =
      ∑ i, ∑ j, (a i * b j) • extendBilinear F (u i) (v j) := by
  rw [map_sum (extendBilinear F), LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul (extendBilinear F), LinearMap.smul_apply, map_sum, map_smul, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (b j) (a i)]

/-- Apply the independent basis changes to the degree-one words. -/
def gaugeWeightOne {X : TopCat.{0}} (b : WeightOneWord → K ⊗[ℚ] Betti X 1)
    (M : Fin 3 → FactorMatrix K) (w : WeightOneWord) : K ⊗[ℚ] Betti X 1 :=
  ∑ v, weightOneGauge M v w • b v

private theorem cupTwoWord_gauge {X : TopCat.{0}} (b : WeightOneWord → K ⊗[ℚ] Betti X 1)
    (M : Fin 3 → FactorMatrix K) (x : TripleIndex) :
    cupTwoWord (gaugeWeightOne b M) x = ∑ y, gaugeMatrix M y x • cupTwoWord b y := by
  let F := singularCohomologyCup (R := ℚ) X 1 1
  change extendBilinear F (∑ v, weightOneGauge M v (leftWord x) • b v)
      (∑ v, weightOneGauge M v (rightWord x) • b v) = _
  rw [extendBilinear_sum]
  let term (p : WeightOneWord × WeightOneWord) :=
    (weightOneGauge M p.1 (leftWord x) * weightOneGauge M p.2 (rightWord x)) •
      extendBilinear F (b p.1) (b p.2)
  refine (Fintype.sum_prod_type term).symm.trans ?_
  symm
  refine Fintype.sum_equiv pairWords _ term fun y => ?_
  have h : gaugeMatrix M y x =
      weightOneGauge M (leftWord y) (leftWord x) * weightOneGauge M (rightWord y) (rightWord x) := by
    rw [gaugeMatrix_apply]
    exact Finset.prod_mul_distrib
  change gaugeMatrix M y x • cupTwoWord b y =
    (weightOneGauge M (leftWord y) (leftWord x) * weightOneGauge M (rightWord y) (rightWord x)) • cupTwoWord b y
  rw [h]

private theorem cupWord_gauge {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1) (M : Fin 3 → FactorMatrix K) (x y : TripleIndex) :
    cupWord f g (gaugeWeightOne b M) x y = ∑ a, ∑ d,
      (gaugeMatrix M a x * gaugeMatrix M d y) • cupWord f g b a d := by
  simp only [cupWord, cupTwoWord_gauge, extendBilinear_sum]

private def cupTable {X Z : TopCat.{0}} (f g : Z ⟶ X) (b : WeightOneWord → K ⊗[ℚ] Betti X 1)
    (T : Matrix TripleIndex TripleIndex K) : K ⊗[ℚ] Betti Z 4 :=
  ∑ x, ∑ y, T x y • cupWord f g b x y

private theorem sum_four_comm {R ι : Type*} [AddCommMonoid R] [Fintype ι] (F : ι → ι → ι → ι → R) :
    (∑ x, ∑ y, ∑ a, ∑ d, F x y a d) = ∑ a, ∑ d, ∑ x, ∑ y, F x y a d := by
  let G (p q : ι × ι) := F p.1 p.2 q.1 q.2
  calc
    _ = ∑ p : ι × ι, ∑ q : ι × ι, G p q := by simp only [Fintype.sum_prod_type, G]
    _ = ∑ q : ι × ι, ∑ p : ι × ι, G p q := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type, G]

omit [Algebra ℚ K] in
private theorem sum_table_congruence {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module K V]
    (A T : Matrix ι ι K) (v : ι → ι → V) :
    (∑ x, ∑ y, T x y • ∑ a, ∑ d, (A a x * A d y) • v a d) =
      ∑ a, ∑ d, (A * T * A.transpose) a d • v a d := by
  simp only [Finset.smul_sum, smul_smul]
  rw [sum_four_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private theorem cupTable_gauge {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1) (M : Fin 3 → FactorMatrix K)
    (T : Matrix TripleIndex TripleIndex K) :
    cupTable f g (gaugeWeightOne b M) T = cupTable f g b (gaugeMatrix M * T * (gaugeMatrix M).transpose) := by
  simp only [cupTable, cupWord_gauge]
  exact sum_table_congruence _ _ _

private theorem projectorCupClass_eq_cupTable {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1) (i : Fin 3) :
    projectorCupClass f g b i = cupTable f g b (extendCoefficients productGram *
      extendCoefficients (exceptionalProjector i)) := by
  simp only [cupTable, projectorCupClass, extendCoefficients, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

private theorem projectorCupClass_gauge {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1) (M : Fin 3 → FactorMatrix K) (i : Fin 3) :
    projectorCupClass f g (gaugeWeightOne b M) i = (determinantProduct M ^ 2) • projectorCupClass f g b i := by
  rw [projectorCupClass_eq_cupTable, cupTable_gauge, gaugeMatrix_mul_polarizedProjector_mul_transpose,
    projectorCupClass_eq_cupTable]
  simp only [cupTable, Matrix.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]

/-- The degree-four class of the projector transforms by the label
permutation and the square of the determinant multiplier of the basis. -/
theorem projectorCupClass_conjugate_with_gauge {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1) (τ : K ≃ₐ[ℚ] K) (σ : Equiv.Perm (Fin 3))
    (M : Fin 3 → FactorMatrix K)
    (hword : ∀ w, scalarConjugate ℚ K (Betti X 1) τ (b w) = gaugeWeightOne b M (w ∘ σ.symm)) (i : Fin 3) :
    scalarConjugate ℚ K (Betti Z 4) τ (projectorCupClass f g b i) =
      (determinantProduct M ^ 2) • projectorCupClass f g b (σ i) := by
  rw [projectorCupClass_conjugate_to f g b (gaugeWeightOne b M) τ σ hword, projectorCupClass_gauge]

/-- Rational weight-one polarization normalization cancels the determinant
multiplier in the actual degree-four projector classes. -/
theorem comparison_projectors_conjugate_with_gauge {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1)
    (compare : Matrix TripleIndex TripleIndex K →ₗ[K] K ⊗[ℚ] Betti Z 4)
    (d : ℚ) (c : K) (hcomparison : ∀ i, compare (extendCoefficients (exceptionalProjector i)) =
      (algebraMap ℚ K d * c ^ 2) • projectorCupClass f g b i)
    (τ : K ≃ₐ[ℚ] K) (σ : Equiv.Perm (Fin 3)) (M : Fin 3 → FactorMatrix K)
    (hword : ∀ w, scalarConjugate ℚ K (Betti X 1) τ (b w) = gaugeWeightOne b M (w ∘ σ.symm))
    (hpolarization : τ c * determinantProduct M = c) (i : Fin 3) :
    scalarConjugate ℚ K (Betti Z 4) τ (compare (extendCoefficients (exceptionalProjector i))) =
      compare (extendCoefficients (exceptionalProjector (σ i))) := by
  simp only [hcomparison, scalarConjugate_smul, map_mul, map_pow, AlgEquiv.commutes,
    projectorCupClass_conjugate_with_gauge f g b τ σ M hword, smul_smul]
  rw [mul_assoc, ← mul_pow, hpolarization]

/-- The same conclusion using the Galois invariance of the polarization
written in the weight-one word coordinates. -/
theorem comparison_projectors_conjugate_of_gram_preserved {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1)
    (compare : Matrix TripleIndex TripleIndex K →ₗ[K] K ⊗[ℚ] Betti Z 4)
    (d : ℚ) (c : K) (hcomparison : ∀ i, compare (extendCoefficients (exceptionalProjector i)) =
      (algebraMap ℚ K d * c ^ 2) • projectorCupClass f g b i)
    (τ : K ≃ₐ[ℚ] K) (σ : Equiv.Perm (Fin 3)) (M : Fin 3 → FactorMatrix K)
    (hword : ∀ w, scalarConjugate ℚ K (Betti X 1) τ (b w) = gaugeWeightOne b M (w ∘ σ.symm))
    (hgram : τ c • (weightOneGauge M * weightOneGram * (weightOneGauge M).transpose) = c • weightOneGram)
    (i : Fin 3) :
    scalarConjugate ℚ K (Betti Z 4) τ (compare (extendCoefficients (exceptionalProjector i))) =
      compare (extendCoefficients (exceptionalProjector (σ i))) :=
  comparison_projectors_conjugate_with_gauge f g b compare d c hcomparison τ σ M hword
    ((scaled_weightOneGauge_preserves_gram_iff M (τ c) c).1 hgram) i

private def weightOneCupTable {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1) (T : Matrix WeightOneWord WeightOneWord K) :
    K ⊗[ℚ] Betti Z 2 :=
  ∑ x, ∑ y, T x y • extendBilinear (TensorProduct.curry (externalCup f g 1 1)) (b x) (b y)

/-- The mixed polarization tensor, placed by the actual two projection
pullbacks and cup product. -/
def polarizationCupClass {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1) : K ⊗[ℚ] Betti Z 2 :=
  weightOneCupTable f g b weightOneGram

private theorem polarizationCupClass_gauge {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1) (M : Fin 3 → FactorMatrix K) :
    polarizationCupClass f g (gaugeWeightOne b M) = determinantProduct M • polarizationCupClass f g b := by
  have h : weightOneCupTable f g (gaugeWeightOne b M) weightOneGram =
      weightOneCupTable f g b (weightOneGauge M * weightOneGram * (weightOneGauge M).transpose) := by
    simp only [weightOneCupTable, gaugeWeightOne, extendBilinear_sum]
    exact sum_table_congruence _ _ _
  rw [polarizationCupClass, h, weightOneGauge_mul_gram_mul_transpose, polarizationCupClass]
  simp only [weightOneCupTable, Matrix.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]

private def weightOneLabelPerm (σ : Equiv.Perm (Fin 3)) : Equiv.Perm WeightOneWord where
  toFun w := w ∘ σ
  invFun w := w ∘ σ.symm
  left_inv w := by funext j; simp
  right_inv w := by funext j; simp

/-- The mixed degree-two class has a single determinant multiplier under
the same semilinear factor changes as the exceptional projectors. -/
theorem polarizationCupClass_conjugate_with_gauge {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1) (τ : K ≃ₐ[ℚ] K) (σ : Equiv.Perm (Fin 3))
    (M : Fin 3 → FactorMatrix K)
    (hword : ∀ w, scalarConjugate ℚ K (Betti X 1) τ (b w) = gaugeWeightOne b M (w ∘ σ.symm)) :
    scalarConjugate ℚ K (Betti Z 2) τ (polarizationCupClass f g b) =
      determinantProduct M • polarizationCupClass f g b := by
  rw [← polarizationCupClass_gauge]
  have hσ (w : WeightOneWord) : ((weightOneLabelPerm σ) w) ∘ σ.symm = w := by
    funext j
    simp [weightOneLabelPerm]
  have hscalar (x y : WeightOneWord) : τ ((weightOneGram : Matrix WeightOneWord WeightOneWord K) x y) =
      weightOneGram x y := by
    rw [weightOneGram_eq_rational_map, AlgEquiv.commutes]
  simp only [polarizationCupClass, weightOneCupTable, map_sum, scalarConjugate_smul, hscalar,
    extendBilinear_conjugate, hword]
  symm
  refine Fintype.sum_equiv (weightOneLabelPerm σ) _ _ fun x => ?_
  refine Fintype.sum_equiv (weightOneLabelPerm σ) _ _ fun y => ?_
  rw [hσ, hσ]
  change _ = (weightOneGram : Matrix WeightOneWord WeightOneWord K) (x ∘ σ) (y ∘ σ) • _
  rw [weightOneGram_relabel]

/-- A nonzero rational mixed polarization in actual degree-two cohomology
supplies the determinant relation needed to descend all three projectors. -/
theorem comparison_projectors_conjugate_of_rational_polarization {X Z : TopCat.{0}} (f g : Z ⟶ X)
    (b : WeightOneWord → K ⊗[ℚ] Betti X 1)
    (compare : Matrix TripleIndex TripleIndex K →ₗ[K] K ⊗[ℚ] Betti Z 4)
    (d : ℚ) (c : K) (hcomparison : ∀ i, compare (extendCoefficients (exceptionalProjector i)) =
      (algebraMap ℚ K d * c ^ 2) • projectorCupClass f g b i)
    (τ : K ≃ₐ[ℚ] K) (σ : Equiv.Perm (Fin 3)) (M : Fin 3 → FactorMatrix K)
    (hword : ∀ w, scalarConjugate ℚ K (Betti X 1) τ (b w) = gaugeWeightOne b M (w ∘ σ.symm))
    (p : Betti Z 2) (hp : (1 : K) ⊗ₜ[ℚ] p ≠ 0)
    (hpol : c • polarizationCupClass f g b = (1 : K) ⊗ₜ[ℚ] p) (i : Fin 3) :
    scalarConjugate ℚ K (Betti Z 4) τ (compare (extendCoefficients (exceptionalProjector i))) =
      compare (extendCoefficients (exceptionalProjector (σ i))) := by
  have hn : polarizationCupClass f g b ≠ 0 := by
    intro h
    exact hp (by simpa only [h, smul_zero] using hpol.symm)
  have h := congrArg (scalarConjugate ℚ K (Betti Z 2) τ) hpol
  simp only [scalarConjugate_smul, polarizationCupClass_conjugate_with_gauge f g b τ σ M hword,
    smul_smul, scalarConjugate_tmul, map_one] at h
  rw [← hpol] at h
  have hdet := smul_left_injective K hn h
  exact comparison_projectors_conjugate_with_gauge f g b compare d c hcomparison τ σ M hword hdet i

#print axioms projectorCupClass_conjugate
#print axioms comparison_projectors_conjugate
#print axioms projectorCupClass_conjugate_with_gauge
#print axioms comparison_projectors_conjugate_with_gauge
#print axioms comparison_projectors_conjugate_of_gram_preserved
#print axioms polarizationCupClass_conjugate_with_gauge
#print axioms comparison_projectors_conjugate_of_rational_polarization

end

end Mumford.ProjectorGalois
