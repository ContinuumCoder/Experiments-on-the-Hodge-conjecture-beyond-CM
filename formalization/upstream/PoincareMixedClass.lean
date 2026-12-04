import MumfordUpstream.ActualDivisorSquare
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ProductCohomology
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Product.Multiplication

/-!
# Mixed Betti class of the Poincaré biextension

The genuine line-bundle tensor identity determines the class on the
point-space product. The primitive degree-one pullback under addition
then turns the polarization class into a mixed external product.
-/

namespace Mumford.PoincareMixedClass

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open AbelianModuli
open AbelianModuli.ReferenceFamily
open Products.CupCohomology Cohomology.Singular.Functor
open Mumford.ExteriorSquare Mumford.ExternalCupKoszul
open Mumford.ExteriorInvariants Mumford.BalancedInvariants Mumford.SlotInvariants
open Mumford.ActualDivisorSquare Module
open scoped CategoryTheory.MonObj TensorProduct

private abbrev pointSpace (A : ExteriorSquare.AbelianVariety) := Betti.Scheme.schemePointSpace A.toOver
private abbrev productSpace (A : ExteriorSquare.AbelianVariety) := TopCat.of (pointSpace A × pointSpace A)

private abbrev polarizationBundle (A : ExteriorSquare.AbelianVariety) :=
  HilbertConstruction.Line.Bundles.LineBundle A.toOver.left
private abbrev productBundle (A : ExteriorSquare.AbelianVariety) :=
  HilbertConstruction.Line.Bundles.LineBundle (A.toOver ⊗ A.toOver).left
private abbrev BiextensionTensorIdentity (A : ExteriorSquare.AbelianVariety)
    (L : polarizationBundle A) (B : productBundle A) :=
  ((B.tensor (L.pullback (fst A.toOver A.toOver).left)).tensor
    (L.pullback (snd A.toOver A.toOver).left)).sheaf ≅ (L.pullback (MonObj.mul (X := A.toOver)).left).sheaf

abbrev c1 (A : ExteriorSquare.AbelianVariety) (L : polarizationBundle A) :=
  Intrinsic.ChernClasses.lineBundleChernClass A.variety.presentation L

/-- The actual first Chern class on the geometric product, pulled back to
the product of the two spaces of complex points. -/
def productC1 (A : ExteriorSquare.AbelianVariety) (B : productBundle A) : Betti (productSpace A) 2 :=
  Intrinsic.ProductCohomology.nativeProductCohomologyPullback A A
    (Intrinsic.ChernClasses.lineBundleChernClass
      (Albanese.Construction.SegreClosed.tensorSmoothProjectivePresentation A.variety.presentation
        A.variety.presentation) B)

private def pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) : Betti Y n →ₗ[ℚ] Betti X n :=
  (singularCohomologyPullback (ModuleCat.of ℚ ℚ) f n).hom

/-- On the Cartesian product, the mixed class of a polarization is the
pullback under addition minus the two coordinate pullbacks. -/
def mixedDifference (A : ExteriorSquare.AbelianVariety) :
    A.variety.rationalCohomology 2 →ₗ[ℚ] Betti (productSpace A) 2 :=
  pullback (Intrinsic.ChernPairing.nativeMultiplication A) 2 - pullback TopCat.prodFst 2 -
    pullback TopCat.prodSnd 2

private theorem productC1_eq_mixedDifference (A : ExteriorSquare.AbelianVariety)
    (L : polarizationBundle A) (B : productBundle A) (e : BiextensionTensorIdentity A L B) :
    productC1 A B = mixedDifference A (c1 A L) := by
  have h := congrArg (Intrinsic.ProductCohomology.nativeProductCohomologyPullback A A)
    (BiextensionChernIdentity.lineBundleChernClass_biextension A L B e)
  rw [map_sub, map_sub, Intrinsic.ProductCohomology.nativeProductCohomologyPullback_mul,
    Intrinsic.ProductCohomology.nativeProductCohomologyPullback_fst,
    Intrinsic.ProductCohomology.nativeProductCohomologyPullback_snd] at h
  exact h

private theorem mixedDifference_cup (A : ExteriorSquare.AbelianVariety)
    (a d : A.variety.rationalCohomology 1) :
    mixedDifference A (singularCohomologyCup (pointSpace A) 1 1 a d) =
      externalCup TopCat.prodFst TopCat.prodSnd 1 1 (a ⊗ₜ[ℚ] d) -
        externalCup TopCat.prodFst TopCat.prodSnd 1 1 (d ⊗ₜ[ℚ] a) := by
  let X := pointSpace A
  let Z := productSpace A
  let m := Intrinsic.ChernPairing.nativeMultiplication A
  let l : Z ⟶ X := TopCat.prodFst
  let r : Z ⟶ X := TopCat.prodSnd
  have hmaps : m = AbelianVariety.DoublingDifference.Constructions.ExteriorCohomology.abelianMulTop A := by
    rfl
  have hprimitive (x : A.variety.rationalCohomology 1) :
      pullback m 1 x = pullback l 1 x + pullback r 1 x := by
    rw [hmaps]
    exact Product.Multiplication.abelianH1_multiplication A x
  have hp (f : Z ⟶ X) : pullback f 2 (singularCohomologyCup X 1 1 a d) =
      singularCohomologyCup Z 1 1 (pullback f 1 a) (pullback f 1 d) :=
    Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback f 1 1 a d
  have hswap : singularCohomologyCup Z 1 1 (pullback r 1 a) (pullback l 1 d) =
      -singularCohomologyCup Z 1 1 (pullback l 1 d) (pullback r 1 a) := by
    have h := Products.CupGradedCommutativity.singularCohomologyCup_graded_comm Z
      (p := 1) (q := 1) (pullback r 1 a) (pullback l 1 d)
    change singularCohomologyCup Z 1 1 (pullback r 1 a) (pullback l 1 d) =
      (-1 : ℚ) ^ (1 * 1) • singularCohomologyCup Z 1 1 (pullback l 1 d) (pullback r 1 a) at h
    simpa only [Nat.mul_one, pow_one, neg_one_smul] using h
  change pullback m 2 _ - pullback l 2 _ - pullback r 2 _ =
    singularCohomologyCup Z 1 1 (pullback l 1 a) (pullback r 1 d) -
      singularCohomologyCup Z 1 1 (pullback l 1 d) (pullback r 1 a)
  rw [hp m, hp l, hp r, hprimitive a, hprimitive d]
  simp only [map_add, LinearMap.add_apply, hswap]
  abel

/-- In degree-one coordinates the mixed difference is the actual
external cup of the antisymmetrized cup table. -/
theorem mixedDifference_eq_external_skew_table (A : ExteriorSquare.AbelianVariety)
    {idx : Type*} [Fintype idx] (b : idx → A.variety.rationalCohomology 1) (T : idx → idx → ℚ)
    (pclass : A.variety.rationalCohomology 2)
    (hpclass : pclass = ∑ i, ∑ j, T i j • singularCohomologyCup (pointSpace A) 1 1 (b i) (b j)) :
    mixedDifference A pclass = externalCup (TopCat.prodFst : productSpace A ⟶ pointSpace A)
      TopCat.prodSnd 1 1 (∑ i, ∑ j, T i j • (b i ⊗ₜ[ℚ] b j - b j ⊗ₜ[ℚ] b i)) := by
  rw [hpclass]
  simp only [map_sum, map_smul, mixedDifference_cup, map_sub]

/-- A nonzero degree-two class has a nonzero alternating degree-one
tensor. The cup of that tensor is twice the given class. -/
theorem skew_table_ne_zero (A : ExteriorSquare.AbelianVariety)
    {idx : Type*} [Fintype idx] (b : idx → A.variety.rationalCohomology 1) (T : idx → idx → ℚ)
    (pclass : A.variety.rationalCohomology 2) (hne : pclass ≠ 0)
    (hpclass : pclass = ∑ i, ∑ j, T i j • singularCohomologyCup (pointSpace A) 1 1 (b i) (b j)) :
    (∑ i, ∑ j, T i j • (b i ⊗ₜ[ℚ] b j - b j ⊗ₜ[ℚ] b i)) ≠ 0 := by
  let cu := TensorProduct.lift (singularCohomologyCup (R := ℚ) (pointSpace A) 1 1)
  have hcu (i j : idx) : cu (b i ⊗ₜ[ℚ] b j - b j ⊗ₜ[ℚ] b i) =
      (2 : ℚ) • singularCohomologyCup (pointSpace A) 1 1 (b i) (b j) := by
    have hs := Products.CupGradedCommutativity.singularCohomologyCup_graded_comm (pointSpace A)
      (p := 1) (q := 1) (b j) (b i)
    change singularCohomologyCup (pointSpace A) 1 1 (b j) (b i) =
      (-1 : ℚ) ^ (1 * 1) • singularCohomologyCup (pointSpace A) 1 1 (b i) (b j) at hs
    rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    change singularCohomologyCup (pointSpace A) 1 1 (b i) (b j) -
      singularCohomologyCup (pointSpace A) 1 1 (b j) (b i) = _
    rw [hs]
    simp only [Nat.mul_one, pow_one, neg_one_smul, sub_neg_eq_add, two_smul]
  intro h
  have h' := congrArg cu h
  simp only [map_sum, map_smul, hcu, map_zero, smul_comm (T _ _) (2 : ℚ), ← Finset.smul_sum, ← hpclass] at h'
  exact (smul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hne) h'

/-- If the polarization class is written as a table of degree-one cups,
its Poincaré biextension is the mixed tensor of the skew part of that
table in the same coordinates. -/
theorem productC1_eq_mixed_table (A : ExteriorSquare.AbelianVariety)
    (L : polarizationBundle A) (B : productBundle A) (e : BiextensionTensorIdentity A L B)
    {idx : Type} [Fintype idx] (b : idx → A.variety.rationalCohomology 1) (T : idx → idx → ℚ)
    (hc : c1 A L = ∑ i, ∑ j, T i j • singularCohomologyCup (pointSpace A) 1 1 (b i) (b j)) :
    productC1 A B = ∑ i, ∑ j, (T i j - T j i) •
      externalCup (TopCat.prodFst : productSpace A ⟶ pointSpace A) TopCat.prodSnd 1 1 (b i ⊗ₜ[ℚ] b j) := by
  rw [productC1_eq_mixedDifference A L B e, hc]
  simp only [map_sum, map_smul, mixedDifference_cup, smul_sub, sub_smul, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

/-- This computes the projected square of the actual biextension class
from the cup coefficients of the polarization. -/
theorem projected_productC1_square (A : ExteriorSquare.AbelianVariety) {H : HodgeOne A}
    (C : CupComparison A H) (L : polarizationBundle A) (B : productBundle A)
    (e : BiextensionTensorIdentity A L B)
    (b : Basis FactorWord ℚ (A.variety.rationalCohomology 1)) (T : FactorWord → FactorWord → ℚ)
    (hc : c1 A L = ∑ i, ∑ j, T i j • singularCohomologyCup (pointSpace A) 1 1 (b i) (b j)) :
    projectedExteriorMatrix C b (singularCohomologyCup (productSpace A) 2 2 (productC1 A B) (productC1 A B)) =
      MixedDivisorSquare.exteriorPairMatrix b (MixedDivisorSquare.square b (fun i j => T i j - T j i)) := by
  rw [productC1_eq_mixed_table A L B e b T hc]
  have h := product_kunneth_22_cup_square_matrix C b (fun i j => T i j - T j i)
  dsimp only at h
  have hp (P : FactorWord × FactorWord → Betti (productSpace A) 2) :
      ∑ i, ∑ j, P (i, j) = ∑ p : FactorWord × FactorWord, P p :=
    (Fintype.sum_prod_type P).symm
  rw [hp (fun p => (T p.1 p.2 - T p.2 p.1) •
    externalCup TopCat.prodFst TopCat.prodSnd 1 1 (b p.1 ⊗ₜ[ℚ] b p.2))]
  exact h

/-- For a basis in which the polarization has the product-pairing
coordinates, the actual biextension square has the signed projector matrix. -/
theorem projected_productC1_square_product_polarization (A : ExteriorSquare.AbelianVariety)
    {H : HodgeOne A} (C : CupComparison A H) (L : polarizationBundle A) (B : productBundle A)
    (e : BiextensionTensorIdentity A L B)
    (b : Basis FactorWord ℚ (A.variety.rationalCohomology 1)) (T : FactorWord → FactorWord → ℚ)
    (hc : c1 A L = ∑ i, ∑ j, T i j • singularCohomologyCup (pointSpace A) 1 1 (b i) (b j))
    (c : ℚ) (hT : (fun i j => T i j - T j i) = c • factorMatrix (fun _ => omegaMatrix (k := ℚ))) :
    projectedExteriorMatrix C b (singularCohomologyCup (productSpace A) 2 2 (productC1 A B) (productC1 A B)) =
      -(c ^ 2 • ((gramMatrix : FourfoldMatrix ℚ) * exteriorProjector)) := by
  exact (projected_productC1_square A C L B e b T hc).trans
    ((congrArg (fun P => MixedDivisorSquare.exteriorPairMatrix b (MixedDivisorSquare.square b P)) hT).trans
      (MixedDivisorSquare.square_scaled_product_polarization_matrix b c))

/-- Every rational degree-two class admits a cup table in any finite
basis of degree-one cohomology, by the actual exterior comparison. -/
theorem exists_degreeTwo_cup_table (A : ExteriorSquare.AbelianVariety) {H : HodgeOne A}
    (C : CupComparison A H) {idx : Type} [Fintype idx]
    (b : Basis idx ℚ (A.variety.rationalCohomology 1)) (z : A.variety.rationalCohomology 2) :
    ∃ T : idx → idx → ℚ, z = ∑ i, ∑ j, T i j • singularCohomologyCup (pointSpace A) 1 1 (b i) (b j) := by
  classical
  let e := Fintype.equivFin idx
  let b' := b.reindex e
  let w := (C.rational 2).symm z
  let wB := b'.exteriorPower 2
  let index (s : Set.powersetCard (Fin (Fintype.card idx)) 2) (k : Fin 2) :=
    e.symm (Set.powersetCard.ofFinEmbEquiv.symm s k)
  let E (i j : idx) := singularCohomologyCup (pointSpace A) 1 1 (b i) (b j)
  let c s := wB.repr w s
  have hmap (s : Set.powersetCard (Fin (Fintype.card idx)) 2) :
      C.rational 2 (wB s) = E (index s 0) (index s 1) := by
    change C.rational 2 (b'.exteriorPower 2 s) = _
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, C.wedge, rationalH1Cup_two]
    simp only [E, index, b', Function.comp_apply, Basis.reindex_apply]
  let T (i j : idx) := ∑ s, if i = index s 0 ∧ j = index s 1 then c s else 0
  refine ⟨T, ?_⟩
  have hz : z = ∑ s, c s • E (index s 0) (index s 1) := by
    have h := congrArg (C.rational 2) (wB.sum_repr w).symm
    simp only [map_sum, map_smul, hmap] at h
    exact ((C.rational 2).apply_symm_apply z).symm.trans h
  rw [hz]
  change _ = ∑ i, ∑ j, T i j • E i j
  let term (i j : idx) (s : Set.powersetCard (Fin (Fintype.card idx)) 2) :=
    (if i = index s 0 ∧ j = index s 1 then c s else 0) • E i j
  calc
    ∑ s, c s • E (index s 0) (index s 1) = ∑ s, ∑ i, ∑ j, term i j s := by
      refine Finset.sum_congr rfl fun s _ => ?_
      symm
      rw [Finset.sum_eq_single (index s 0)]
      · rw [Finset.sum_eq_single (index s 1)]
        · simp [term]
        · intro j _ hj
          simp [term, hj]
        · simp
      · intro i _ hi
        simp [term, hi]
      · simp
    _ = ∑ i, ∑ s, ∑ j, term i j s := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ s, term i j s := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [T, term, Finset.sum_smul]

#print axioms productC1_eq_mixed_table
#print axioms projected_productC1_square
#print axioms projected_productC1_square_product_polarization
#print axioms exists_degreeTwo_cup_table

end

end Mumford.PoincareMixedClass
