import MumfordUpstream.MumfordSquareDivisorComparison
import MumfordUpstream.ActualDivisorCupsOverField
import Mumford.BinaryTensorNormalization

/-! # Matrices of divisor products on the original abelian square -/

namespace Mumford.MumfordSquare

open CategoryTheory Module
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.ExternalCupKoszul Mumford.ActualDivisorSquare Mumford.GeometricCorrespondences
open Mumford.MixedKunnethCoefficientCup Mumford.ExteriorTensor Mumford.BalancedInvariants
open Mumford.ExteriorSquare (tensorPair tensorPair_exteriorEmbedding_ιMulti tensorPair_of_polarizationVector)
open Mumford.ExteriorSquare (HodgeOne CupComparison FactorWord factorMatrix)
open Mumford.ExteriorInvariants (FourfoldWord FourfoldMatrix exteriorProjector polarizationVector
  polarizationVector_factorMatrix trivialExteriorProjector)
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 4096

variable (K : Type*) [Field K] [Algebra ℚ K]

private abbrev P (A : AbelianVariety) := Betti.Scheme.schemePointSpace A.toOver
private abbrev X (A : AbelianVariety) := TopCat.of (P A × P A)

private abbrev compareTensor (A : AbelianVariety) (n : ℕ) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K
    (A.variety.rationalCohomology n) (A.variety.rationalCohomology n)

/-- Projection of actual cohomology of the scheme product to the
middle Künneth component, with its coefficients extended. -/
def squareKunneth22OverField (A : AbelianVariety) :
    (K ⊗[ℚ] (square A).rationalCohomology 4) →ₗ[K]
      ((K ⊗[ℚ] A.variety.rationalCohomology 2) ⊗[K] (K ⊗[ℚ] A.variety.rationalCohomology 2)) :=
  (compareTensor K A 2).toLinearMap.comp
    ((nativeSquareKunneth22 A).baseChange K)

/-- Inclusion of the same tensor in the geometric product after extension
of coefficients. -/
def squareExternal22OverField (A : AbelianVariety) :
    ((K ⊗[ℚ] A.variety.rationalCohomology 2) ⊗[K] (K ⊗[ℚ] A.variety.rationalCohomology 2)) →ₗ[K]
      K ⊗[ℚ] (square A).rationalCohomology 4 :=
  ((nativeSquareExternal22 A).baseChange K).comp (compareTensor K A 2).symm.toLinearMap

theorem squareKunneth22OverField_external (A : AbelianVariety)
    (z : (K ⊗[ℚ] A.variety.rationalCohomology 2) ⊗[K] (K ⊗[ℚ] A.variety.rationalCohomology 2)) :
    squareKunneth22OverField K A (squareExternal22OverField K A z) = z := by
  have h : (nativeSquareKunneth22 A).comp (nativeSquareExternal22 A) = LinearMap.id :=
    LinearMap.ext (nativeSquareKunneth22_external A)
  have hK := congrArg (LinearMap.baseChange K) h
  simp only [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hK
  have hz := LinearMap.congr_fun hK ((compareTensor K A 2).symm z)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hz
  simp only [squareKunneth22OverField, squareExternal22OverField, LinearMap.comp_apply,
    LinearEquiv.coe_coe, hz, LinearEquiv.apply_symm_apply]

theorem squareKunneth22OverField_mixedCup (A : AbelianVariety)
    (m : A.variety.rationalCohomology 1 ⊗[ℚ] A.variety.rationalCohomology 1)
    (x : (square A).rationalCohomology 2)
    (hx : squarePairPullback A 2 x = externalCup (TopCat.prodFst : X A ⟶ P A) TopCat.prodSnd 1 1 m) :
    letI := abelian_homology_finite A
    let z := compareTensor K A 1 ((1 : K) ⊗ₜ[ℚ] m)
    squareKunneth22OverField K A ((1 : K) ⊗ₜ[ℚ] evenCup (square A) 1 1 x x) =
      coefficientMixedKunnethProduct K (P A) (P A) z z := by
  let := abelian_homology_finite A
  dsimp only
  rw [squareKunneth22OverField, LinearMap.comp_apply, LinearMap.baseChange_tmul]
  change compareTensor K A 2 ((1 : K) ⊗ₜ[ℚ] abelianKunnethProjection22 A
    (squarePairPullback A 4 (evenCup (square A) 1 1 x x))) = _
  rw [squarePairPullback_evenCup, hx]
  exact (coefficientMixedKunnethProduct_of_rational K (P A) (P A) m m).symm

theorem squareKunneth22OverField_axisCup (A : AbelianVariety)
    (η : A.variety.rationalCohomology 2) (x y : (square A).rationalCohomology 2)
    (hx : squarePairPullback A 2 x = Cohomology.Singular.Functor.singularCohomologyPullback
      (ModuleCat.of ℚ ℚ) (TopCat.prodFst : X A ⟶ P A) 2 η)
    (hy : squarePairPullback A 2 y = Cohomology.Singular.Functor.singularCohomologyPullback
      (ModuleCat.of ℚ ℚ) (TopCat.prodSnd : X A ⟶ P A) 2 η) :
    squareKunneth22OverField K A ((1 : K) ⊗ₜ[ℚ] evenCup (square A) 1 1 x y) =
      ((1 : K) ⊗ₜ[ℚ] η) ⊗ₜ[K] ((1 : K) ⊗ₜ[ℚ] η) := by
  let := abelian_homology_finite A
  rw [squareKunneth22OverField, LinearMap.comp_apply, LinearMap.baseChange_tmul]
  change compareTensor K A 2 ((1 : K) ⊗ₜ[ℚ] abelianKunnethProjection22 A
    (squarePairPullback A 4 (evenCup (square A) 1 1 x y))) = _
  rw [squarePairPullback_evenCup, hx, hy, abelianKunnethProjection22,
    SquareDivisorKunneth.projection22_left_right, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]

/-- The product of the two actual pullbacks has the rank-one matrix of
the polarization vector in the chosen exterior-square coordinates. -/
theorem actualAxisDivisorProduct_matrix [CharZero K] (A : AbelianVariety)
    {ι : Type*} [LinearOrder ι] {H : HodgeOne A} (C : CupComparison A H)
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A))
    (η : A.variety.rationalCohomology 2) (x y : (square A).rationalCohomology 2)
    (hx : squarePairPullback A 2 x = Cohomology.Singular.Functor.singularCohomologyPullback
      (ModuleCat.of ℚ ℚ) (TopCat.prodFst : X A ⟶ P A) 2 η)
    (hy : squarePairPullback A 2 y = Cohomology.Singular.Functor.singularCohomologyPullback
      (ModuleCat.of ℚ ℚ) (TopCat.prodSnd : X A ⟶ P A) 2 η) :
    let L := abelianScalarExterior (K := K) C 2 b₀
    let d := Mumford.ExteriorSquare.wordCoordinates b
      (Mumford.ExteriorSquare.exteriorEmbedding K (extendedH1 K A) (L.symm ((1 : K) ⊗ₜ[ℚ] η)))
    MixedDivisorSquare.exteriorPairMatrix b
      (TensorProduct.map L.symm.toLinearMap L.symm.toLinearMap
        (squareKunneth22OverField K A ((1 : K) ⊗ₜ[ℚ] evenCup (square A) 1 1 x y))) =
      Matrix.vecMulVec d d := by
  dsimp only
  rw [squareKunneth22OverField_axisCup K A η x y hx hy, TensorProduct.map_tmul,
    MixedDivisorSquare.exteriorPairMatrix_tmul]
  rfl

/-- The polarization of the original Hodge structure lies in the
alternating line of the three independent split standard representations. -/
theorem polarizationCoordinates_of_splitAction [CharZero K] (e : K →ₐ[ℚ] ℂ) (A : AbelianVariety)
    {ι : Type*} [Fintype ι] [LinearOrder ι] {H : HodgeOne A} (C : CupComparison A H)
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A))
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : extendedH1 ℂ A ≃ₗ[ℂ] extendedH1 ℂ A,
        (∀ x, Mumford.HodgeCircle.extendCoefficients e _ (Mumford.ExteriorSquare.factorAction b M x) =
          S (Mumford.HodgeCircle.extendCoefficients e _ x)) ∧
        S ∈ Mumford.HodgeCircle.rationalAlgebraicHodgeGroup H b₀)
    (η : A.variety.rationalCohomology 2) (hη : A.variety.IsRationalHodgeClass 1 η) :
    let L := abelianScalarExterior (K := K) C 2 b₀
    let d := Mumford.ExteriorSquare.wordCoordinates b
      (Mumford.ExteriorSquare.exteriorEmbedding K (extendedH1 K A) (L.symm ((1 : K) ⊗ₜ[ℚ] η)))
    ∃ c : K, d = c • polarizationVector := by
  let L := abelianScalarExterior (K := K) C 2 b₀
  let v := L.symm ((1 : K) ⊗ₜ[ℚ] η)
  let w := Mumford.ExteriorSquare.exteriorEmbedding K (extendedH1 K A) v
  change ∃ c : K, Mumford.ExteriorSquare.wordCoordinates b w = c • polarizationVector
  apply Mumford.ExteriorInvariants.exists_smul_polarizationVector_of_fixed
  intro M hM
  obtain ⟨S, hS, hHG⟩ := hgroup M hM
  have h := Mumford.HodgeCircle.splitAction_fixes_hodge_of_algebraic_group C b₀ e
    (Mumford.ExteriorSquare.factorAction b M) S hS hHG 1 η hη
  have hv : exteriorPower.map 2 (Mumford.ExteriorSquare.factorAction b M) v = v := by
    apply L.injective
    exact h.trans (L.apply_symm_apply _).symm
  rw [← Mumford.ExteriorSquare.wordCoordinates_tensorSquareMap,
    show w = Mumford.ExteriorSquare.exteriorEmbedding K (extendedH1 K A) v from rfl,
    ← Mumford.ExteriorSquare.exteriorEmbedding_map, hv]

private def alternatingCoordinate : FourfoldWord := fun _ => ![0, 1]

private theorem polarizationVector_alternatingCoordinate :
    polarizationVector alternatingCoordinate = (1 : K) := by
  rw [polarizationVector_factorMatrix]
  simp [factorMatrix, alternatingCoordinate, omegaMatrix]

/-- The coefficient of the product alternating vector in a rational
degree-two class, read from the coordinate with value one in that vector. -/
def squarePolarizationScalar [CharZero K] (A : AbelianVariety) {idx : Type*} [LinearOrder idx]
    {H : HodgeOne A} (C : CupComparison A H) (b₀ : Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A)) (p : A.variety.rationalCohomology 2) : K :=
  Mumford.ExteriorSquare.wordCoordinates b
    (Mumford.ExteriorSquare.exteriorEmbedding K (extendedH1 K A)
      ((abelianScalarExterior (K := K) C 2 b₀).symm ((1 : K) ⊗ₜ[ℚ] p))) alternatingCoordinate

theorem squarePolarizationScalar_eq_of_coordinates [CharZero K] (A : AbelianVariety)
    {idx : Type*} [LinearOrder idx] {H : HodgeOne A} (C : CupComparison A H)
    (b₀ : Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A)) (p : A.variety.rationalCohomology 2) (a : K)
    (ha : Mumford.ExteriorSquare.wordCoordinates b
      (Mumford.ExteriorSquare.exteriorEmbedding K (extendedH1 K A)
        ((abelianScalarExterior (K := K) C 2 b₀).symm ((1 : K) ⊗ₜ[ℚ] p))) = a • polarizationVector) :
    squarePolarizationScalar K A C b₀ b p = a := by
  unfold squarePolarizationScalar
  rw [ha]
  change a * polarizationVector alternatingCoordinate = a
  rw [polarizationVector_alternatingCoordinate, mul_one]

/-- The skew coefficients of a rational cup table become exactly the
product pairing in the splitting-field basis. The factor of two comes
from the normalized exterior embedding. -/
theorem skewCupTable_productPolarization [CharZero K] (A : AbelianVariety)
    {ι : Type*} [Fintype ι] [LinearOrder ι] {H : HodgeOne A} (C : CupComparison A H)
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A))
    (η : A.variety.rationalCohomology 2) (T : ι → ι → ℚ)
    (hη : η = ∑ i, ∑ j, T i j • Products.CupCohomology.singularCohomologyCup (P A) 1 1 (b₀ i) (b₀ j))
    (a : K)
    (ha : Mumford.ExteriorSquare.wordCoordinates b
      (Mumford.ExteriorSquare.exteriorEmbedding K (extendedH1 K A)
        ((abelianScalarExterior (K := K) C 2 b₀).symm ((1 : K) ⊗ₜ[ℚ] η))) = a • polarizationVector) :
    compareTensor K A 1 ((1 : K) ⊗ₜ[ℚ]
      (∑ i, ∑ j, T i j • (b₀ i ⊗ₜ[ℚ] b₀ j - b₀ j ⊗ₜ[ℚ] b₀ i))) =
      ∑ p : FactorWord × FactorWord, (((2 * a) • factorMatrix (fun _ => omegaMatrix (k := K))) p.1 p.2) •
        (b p.1 ⊗ₜ[K] b p.2) := by
  let V := extendedH1 K A
  let L := abelianScalarExterior (K := K) C 2 b₀
  let u (i : ι) : V := (1 : K) ⊗ₜ[ℚ] b₀ i
  let v := L.symm ((1 : K) ⊗ₜ[ℚ] η)
  let w := Mumford.ExteriorSquare.exteriorEmbedding K V v
  let scale := algebraMap ℚ K
  let W (i j : ι) := exteriorPower.ιMulti K 2 (![u i, u j] : Fin 2 → V)
  let Q (i j : ι) := u i ⊗ₜ[K] u j - u j ⊗ₜ[K] u i
  have hW (i j : ι) : L (W i j) =
      (1 : K) ⊗ₜ[ℚ] Products.CupCohomology.singularCohomologyCup (P A) 1 1 (b₀ i) (b₀ j) := by
    change L (exteriorPower.ιMulti K 2 ![u i, u j]) = _
    rw [← coefficientBettiCup_eq_wedge C b₀, coefficientBettiCup_tmul, one_mul]
  have hv : v = ∑ i, ∑ j, scale (T i j) • W i j := by
    apply L.injective
    change L (L.symm ((1 : K) ⊗ₜ[ℚ] η)) = _
    rw [L.apply_symm_apply, hη]
    simp only [map_sum, map_smul, hW, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul K]
  have hpair : tensorPair K V w = ∑ i, ∑ j, ((1 / 2 : K) * scale (T i j)) • Q i j := by
    change tensorPair K V (Mumford.ExteriorSquare.exteriorEmbedding K V v) = _
    rw [hv]
    simp only [map_sum, map_smul, W, tensorPair_exteriorEmbedding_ιMulti, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Q, smul_smul, mul_comm (1 / 2 : K)]
  have hcmp : compareTensor K A 1 ((1 : K) ⊗ₜ[ℚ]
      (∑ i, ∑ j, T i j • (b₀ i ⊗ₜ[ℚ] b₀ j - b₀ j ⊗ₜ[ℚ] b₀ i))) =
      ∑ i, ∑ j, scale (T i j) • Q i j := by
    let f := ((compareTensor K A 1).toLinearMap.restrictScalars ℚ).comp
      (TensorProduct.mk ℚ K _ 1)
    change f _ = _
    simp only [map_sum, map_smul, map_sub]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ht (x y : ι) : f (b₀ x ⊗ₜ[ℚ] b₀ y) = u x ⊗ₜ[K] u y := by
      change compareTensor K A 1 ((1 : K) ⊗ₜ[ℚ] (b₀ x ⊗ₜ[ℚ] b₀ y)) = _
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
    rw [ht, ht]
    exact (IsScalarTower.algebraMap_smul K (T i j) (Q i j)).symm
  have htwo : (2 : K) * (1 / 2 : K) = 1 := by norm_num
  calc
    _ = (2 : K) • tensorPair K V w := by
      rw [hcmp, hpair]
      simp only [Finset.smul_sum, smul_smul, ← mul_assoc, htwo, one_mul]
    _ = _ := by
      rw [tensorPair_of_polarizationVector b w a ha]
      simp only [Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- If the mixed class is specified by the product polarization in the
split basis, its square in the actual Betti cohomology of the scheme
product gives the signed exterior projector matrix. -/
theorem actualMixedDivisorSquare_matrix [CharZero K] (A : AbelianVariety)
    {ι : Type*} [LinearOrder ι] {H : HodgeOne A} (C : CupComparison A H)
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A))
    (m : A.variety.rationalCohomology 1 ⊗[ℚ] A.variety.rationalCohomology 1)
    (x : (square A).rationalCohomology 2)
    (hx : squarePairPullback A 2 x = externalCup (TopCat.prodFst : X A ⟶ P A) TopCat.prodSnd 1 1 m)
    (c : K) (hm : compareTensor K A 1 ((1 : K) ⊗ₜ[ℚ] m) =
      ∑ p : FactorWord × FactorWord, ((c • factorMatrix (fun _ => omegaMatrix (k := K))) p.1 p.2) •
        (b p.1 ⊗ₜ[K] b p.2)) :
    let L := abelianScalarExterior (K := K) C 2 b₀
    MixedDivisorSquare.exteriorPairMatrix b
      (TensorProduct.map L.symm.toLinearMap L.symm.toLinearMap
        (squareKunneth22OverField K A ((1 : K) ⊗ₜ[ℚ] evenCup (square A) 1 1 x x))) =
      -(c ^ 2 • ((gramMatrix : FourfoldMatrix K) * exteriorProjector)) := by
  let := abelian_homology_finite A
  dsimp only
  rw [squareKunneth22OverField_mixedCup K A m x hx, hm]
  exact coefficientMixedKunnethProduct_polarization_matrix C b₀ b c

#print axioms squareKunneth22OverField_mixedCup
#print axioms squareKunneth22OverField_external
#print axioms actualAxisDivisorProduct_matrix
#print axioms polarizationCoordinates_of_splitAction
#print axioms skewCupTable_productPolarization
#print axioms actualMixedDivisorSquare_matrix

end

end Mumford.MumfordSquare
