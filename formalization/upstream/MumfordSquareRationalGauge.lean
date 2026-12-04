import MumfordUpstream.MumfordSquareProjectorCup

/-! # Rational normalization of the mixed polarization on the abelian square -/

namespace Mumford.MumfordSquare

open CategoryTheory Module
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Cohomology.Singular.Functor Products.CupCohomology
open Mumford.ActualDivisorSquare Mumford.BalancedInvariants Mumford.Contractions Mumford.ExteriorTensor
open Mumford.ExteriorSquare (HodgeOne CupComparison FactorWord factorMatrix factorAction)
open Mumford.ExternalCupKoszul Mumford.FactorGauge Mumford.ProjectorGalois Mumford.HodgeCircle
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]

private abbrev P (A : AbelianVariety) := Betti.Scheme.schemePointSpace A.toOver
private abbrev X (A : AbelianVariety) := TopCat.of (P A × P A)

private def wordEquiv : WeightOneWord ≃ FactorWord :=
  Equiv.piCongrRight fun _ =>
    { toFun := fun x => if x then 1 else 0
      invFun := fun j => decide (j = 1)
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro j; fin_cases j <;> rfl }

omit [Algebra ℚ K] [CharZero K] in
private theorem gram_reindex (x y : WeightOneWord) :
    (factorMatrix (fun _ => omegaMatrix (k := K))) (wordEquiv x) (wordEquiv y) = weightOneGram x y := by
  change (∏ l, omegaMatrix (k := K) (wordEquiv x l) (wordEquiv y l)) = _
  unfold weightOneGram weightOneGauge
  apply Finset.prod_congr rfl
  intro l _
  let p (v : Bool) : Plane K := if v then (0, 1) else (1, 0)
  change omegaMatrix (k := K) (if x l then 1 else 0) (if y l then 1 else 0) = omega (p (x l)) (p (y l))
  cases hx : x l <;> cases hy : y l <;> norm_num [hx, hy, omegaMatrix, p, omega]

private abbrev splitExternal11 (A : AbelianVariety) :
    (extendedH1 K A ⊗[K] extendedH1 K A) →ₗ[K] K ⊗[ℚ] (square A).rationalCohomology 2 :=
  ((externalCup (firstProjection A) (secondProjection A) 1 1).baseChange K).comp
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K
      (A.variety.rationalCohomology 1) (A.variety.rationalCohomology 1)).symm.toLinearMap

private theorem mixedExternal11_eq_actual (A : AbelianVariety)
    (m : A.variety.rationalCohomology 1 ⊗[ℚ] A.variety.rationalCohomology 1)
    (p : (square A).rationalCohomology 2)
    (hp : squarePairPullback A 2 p = externalCup (TopCat.prodFst : X A ⟶ P A) TopCat.prodSnd 1 1 m) :
    externalCup (firstProjection A) (secondProjection A) 1 1 m = p := by
  let e := nativeSquarePointIso A
  let Q := ModuleCat.of ℚ ℚ
  have h := externalCup_pullback (TopCat.prodFst : X A ⟶ P A) TopCat.prodSnd e.inv 1 1 m
  change singularCohomologyPullback Q e.inv 2 (externalCup (TopCat.prodFst : X A ⟶ P A) TopCat.prodSnd 1 1 m) = _ at h
  rw [← hp] at h
  change singularCohomologyPullback Q e.inv 2 (singularCohomologyPullback Q e.hom 2 p) =
    externalCup (firstProjection A) (secondProjection A) 1 1 m at h
  rw [← ConcreteCategory.comp_apply, ← singularCohomologyPullback_comp, e.inv_hom_id,
    singularCohomologyPullback_id] at h
  exact h.symm

omit [CharZero K] in
private theorem splitExternal11_table (A : AbelianVariety) (b : Basis FactorWord K (extendedH1 K A)) (c : K) :
    splitExternal11 A (∑ p : FactorWord × FactorWord, (((c • factorMatrix (fun _ => omegaMatrix (k := K))) p.1 p.2)) •
      (b p.1 ⊗ₜ[K] b p.2)) =
    c • polarizationCupClass (firstProjection A) (secondProjection A) (booleanSplitBasis A b) := by
  let E := externalCup (firstProjection A) (secondProjection A) 1 1
  have hE : TensorProduct.lift (TensorProduct.curry E) = E := by
    apply TensorProduct.ext'
    intro x y
    rw [TensorProduct.lift.tmul, TensorProduct.curry_apply]
  change _ = c • (∑ x : WeightOneWord, ∑ y : WeightOneWord, (weightOneGram : Matrix WeightOneWord WeightOneWord K) x y •
    extendBilinear (TensorProduct.curry E) (booleanSplitBasis A b x) (booleanSplitBasis A b y))
  simp only [extendBilinear, hE]
  simp only [TensorProduct.curry_apply, map_sum, map_smul, Fintype.sum_prod_type,
    Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  symm
  refine Fintype.sum_equiv wordEquiv _ _ (fun x => ?_)
  refine Fintype.sum_equiv wordEquiv _ _ (fun y => ?_)
  rw [gram_reindex]
  rfl

/-- A polarization with exterior coordinate scalar `a` gives the exact
coefficient `2 * a` on the mixed Poincaré class of the original square. -/
theorem native_mixed_polarization_normalization_of_coordinates (A : AbelianVariety)
    {ι : Type} [Fintype ι] [LinearOrder ι] {H : HodgeOne A} (C : CupComparison A H)
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1)) (b : Basis FactorWord K (extendedH1 K A))
    (pclass : A.variety.rationalCohomology 2) (hpclass : A.variety.IsRationalHodgeClass 1 pclass) (hne : pclass ≠ 0)
    (a : K) (ha : Mumford.ExteriorSquare.wordCoordinates b
      (Mumford.ExteriorSquare.exteriorEmbedding K (extendedH1 K A)
        ((abelianScalarExterior (K := K) C 2 b₀).symm ((1 : K) ⊗ₜ[ℚ] pclass))) =
      a • Mumford.ExteriorInvariants.polarizationVector) :
    ∃ p : (square A).rationalCohomology 2, 2 * a ≠ 0 ∧ (1 : K) ⊗ₜ[ℚ] p ≠ 0 ∧
      (2 * a) • polarizationCupClass (firstProjection A) (secondProjection A) (booleanSplitBasis A b) =
        (1 : K) ⊗ₜ[ℚ] p := by
  obtain ⟨T, l, p, r, hT, hm, hl, hp, hr, hlH, hpH, hrH⟩ :=
    square_polarization_classes A C b₀ pclass hpclass hne
  let m := ∑ i, ∑ j, T i j • (b₀ i ⊗ₜ[ℚ] b₀ j - b₀ j ⊗ₜ[ℚ] b₀ i)
  have hm' : m ≠ 0 := hm
  have hp' : p ≠ 0 := by
    let := abelian_homology_finite A
    intro hz
    apply hm'
    apply ExternalKunneth.externalCup_injective (P A) (P A) 1 1
    rw [map_zero, ← hp, hz, map_zero]
  have hpK : (1 : K) ⊗ₜ[ℚ] p ≠ 0 := by
    intro hz
    apply hp'
    exact Module.Flat.tensorProduct_mk_injective (R := ℚ) (S := K) (M := (square A).rationalCohomology 2)
      (hz.trans (map_zero (TensorProduct.mk ℚ K ((square A).rationalCohomology 2) 1)).symm)
  have htable := skewCupTable_productPolarization K A C b₀ b pclass T hT a ha
  let D := TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K
    (A.variety.rationalCohomology 1) (A.variety.rationalCohomology 1)
  have hlift : splitExternal11 A (D ((1 : K) ⊗ₜ[ℚ] m)) = (1 : K) ⊗ₜ[ℚ] p := by
    change (externalCup (firstProjection A) (secondProjection A) 1 1).baseChange K
      (D.symm (D ((1 : K) ⊗ₜ[ℚ] m))) = _
    rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, mixedExternal11_eq_actual A m p hp]
  have hpol : (2 * a) • polarizationCupClass (firstProjection A) (secondProjection A) (booleanSplitBasis A b) =
      (1 : K) ⊗ₜ[ℚ] p := by
    rw [← splitExternal11_table A b, ← htable]
    exact hlift
  refine ⟨p, ?_, hpK, hpol⟩
  intro hz
  exact hpK (by simpa only [hz, zero_smul] using hpol.symm)

/-- The mixed Poincaré class supplies the nonzero rational normalization of
the split alternating polarization tensor on the original scheme square. -/
theorem exists_native_mixed_polarization_normalization (k : K →ₐ[ℚ] ℂ) (A : AbelianVariety)
    {ι : Type} [Fintype ι] [LinearOrder ι] {H : HodgeOne A} (C : CupComparison A H)
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1)) (b : Basis FactorWord K (extendedH1 K A))
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : extendedH1 ℂ A ≃ₗ[ℂ] extendedH1 ℂ A,
        (∀ x, extendCoefficients k _ (factorAction b M x) = S (extendCoefficients k _ x)) ∧
        S ∈ rationalAlgebraicHodgeGroup H b₀)
    (pclass : A.variety.rationalCohomology 2) (hpclass : A.variety.IsRationalHodgeClass 1 pclass) (hne : pclass ≠ 0) :
    ∃ (c : K) (p : (square A).rationalCohomology 2), c ≠ 0 ∧ (1 : K) ⊗ₜ[ℚ] p ≠ 0 ∧
      c • polarizationCupClass (firstProjection A) (secondProjection A) (booleanSplitBasis A b) = (1 : K) ⊗ₜ[ℚ] p := by
  obtain ⟨a, ha⟩ := polarizationCoordinates_of_splitAction K k A C b₀ b hgroup pclass hpclass
  obtain ⟨p, hc, hp, hpol⟩ := native_mixed_polarization_normalization_of_coordinates A C b₀ b pclass hpclass hne a ha
  exact ⟨2 * a, p, hc, hp, hpol⟩

#print axioms native_mixed_polarization_normalization_of_coordinates
#print axioms exists_native_mixed_polarization_normalization

end

end Mumford.MumfordSquare
