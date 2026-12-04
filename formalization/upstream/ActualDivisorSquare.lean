import Mumford.MixedDivisorSquare
import MumfordUpstream.ActualExteriorSquare
import MumfordUpstream.ExternalCupKoszul
import MumfordUpstream.ExternalKunneth
import OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe

/-!
# Transport of the mixed divisor square into actual `H² ⊗ H²`

The exterior-square tensor and the actual external cup product give the
same class on the product. For a polarization table this comparison
combines with `MixedDivisorSquare.square_product_polarization_matrix`.
-/

namespace Mumford.ActualDivisorSquare

set_option maxRecDepth 4096

noncomputable section

open CategoryTheory Module OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Mumford.ExteriorSquare Mumford.ExteriorInvariants Mumford.ExternalCupKoszul
open Mumford.BalancedInvariants Mumford.SlotInvariants
open Products.CupCohomology Products.CupCohomologyAlgebra
open scoped TensorProduct

private abbrev abelianSpace (A : ExteriorSquare.AbelianVariety) := Betti.Scheme.schemePointSpace A.toOver

theorem abelian_homology_finite (A : ExteriorSquare.AbelianVariety) (n : ℕ) :
    FiniteDimensional ℚ
      ((Cohomology.Singular.Evaluation.singularScalarChains (R := ℚ) (abelianSpace A)).homology n) := by
  let : FiniteDimensional ℚ (A.variety.rationalCohomology n) :=
    Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness.integralProjective_cohomology_finite
      A.variety n
  exact Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness.finite_homology_of_finite_cohomology
    (abelianSpace A) n

/-- The middle `(2,2)` Künneth projection on the actual complex abelian product. -/
def abelianKunnethProjection22 (A : ExteriorSquare.AbelianVariety) :
    Betti (TopCat.of (abelianSpace A × abelianSpace A)) 4 →ₗ[ℚ]
      A.variety.rationalCohomology 2 ⊗[ℚ] A.variety.rationalCohomology 2 := by
  letI := abelian_homology_finite A
  exact ExternalKunneth.projection (abelianSpace A) (abelianSpace A) 2 2

theorem rationalH1Cup_two (A : ExteriorSquare.AbelianVariety)
    (v : Fin 2 → A.variety.rationalCohomology 1) :
    A.rationalH1Cup 2 v = singularCohomologyCup (abelianSpace A) 1 1 (v 0) (v 1) := by
  let X := abelianSpace A
  change singularCohomologyCup X 1 1
      (singularCohomologyCup X 0 1 (singularCohomologyCupUnit X) (v 0)) (v 1) = _
  have hunit : singularCohomologyCup X 0 1 (singularCohomologyCupUnit X) (v 0) = v 0 :=
    cohomologyCupUnit_cup (TopCat.toSSet.obj X) (p := 1) (v 0)
  rw [hunit]

def rearrangeMixedIndices : ((FactorWord × FactorWord) × (FactorWord × FactorWord)) ≃
    FourfoldWord × FourfoldWord where
  toFun p := (fun l => ![p.1.1 l, p.2.1 l], fun l => ![p.1.2 l, p.2.2 l])
  invFun p := ((fun l => p.1 l 0, fun l => p.2 l 0), (fun l => p.1 l 1, fun l => p.2 l 1))
  left_inv p := rfl
  right_inv := by
    rintro ⟨a, c⟩
    apply Prod.ext <;> funext l i <;> fin_cases i <;> rfl

/-- The actual cup square of the mixed external-product class is the
external product of the signed exterior-square tensor in the paper. -/
theorem cup_square_eq_external_of_exterior_square
    {A : ExteriorSquare.AbelianVariety} {H : HodgeOne A} (C : CupComparison A H)
    {Z : TopCat.{0}} (f g : Z ⟶ abelianSpace A)
    (b : Basis FactorWord ℚ (A.variety.rationalCohomology 1))
    (P : FactorWord → FactorWord → ℚ) :
    let mixed := ∑ p : FactorWord × FactorWord, P p.1 p.2 •
      externalCup f g 1 1 (b p.1 ⊗ₜ[ℚ] b p.2)
    singularCohomologyCup Z 2 2 mixed mixed = externalCup f g 2 2
      (TensorProduct.map (C.rational 2).toLinearMap (C.rational 2).toLinearMap
        (MixedDivisorSquare.square b P)) := by
  dsimp only
  refine (cup_square_weighted_external_11 f g (fun p : FactorWord × FactorWord => P p.1 p.2)
    (fun p => b p.1) (fun p => b p.2)).trans ?_
  apply congrArg (externalCup f g 2 2)
  let F := TensorProduct.map (C.rational 2).toLinearMap (C.rational 2).toLinearMap
  let s := ∑ a : FourfoldWord, ∑ c : FourfoldWord,
      (P (fun l => a l 0) (fun l => c l 0) * P (fun l => a l 1) (fun l => c l 1)) •
      (exteriorPower.ιMulti ℚ 2 (fun i => b (fun l => a l i)) ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ 2 (fun i => b (fun l => c l i)))
  have ht : MixedDivisorSquare.square b P = -s := MixedDivisorSquare.square_basis_expansion b P
  change _ = F (MixedDivisorSquare.square b P)
  refine Eq.trans ?_ (congrArg F ht.symm)
  refine Eq.trans (congrArg Neg.neg ?_) (map_neg F s).symm
  simp only [F, s, map_sum, map_smul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    C.wedge, rationalH1Cup_two]
  let L (p : (FactorWord × FactorWord) × (FactorWord × FactorWord)) :=
    (P p.1.1 p.1.2 * P p.2.1 p.2.2) •
      (singularCohomologyCup (abelianSpace A) 1 1 (b p.1.1) (b p.2.1) ⊗ₜ[ℚ]
        singularCohomologyCup (abelianSpace A) 1 1 (b p.1.2) (b p.2.2))
  let R (p : FourfoldWord × FourfoldWord) :=
    (P (fun l => p.1 l 0) (fun l => p.2 l 0) * P (fun l => p.1 l 1) (fun l => p.2 l 1)) •
      (singularCohomologyCup (abelianSpace A) 1 1 (b fun l => p.1 l 0) (b fun l => p.1 l 1) ⊗ₜ[ℚ]
        singularCohomologyCup (abelianSpace A) 1 1 (b fun l => p.2 l 0) (b fun l => p.2 l 1))
  refine (Fintype.sum_prod_type L).symm.trans ((Fintype.sum_equiv rearrangeMixedIndices L R ?_).trans
    (Fintype.sum_prod_type R))
  intro p
  rfl

/-- The canonical rational Künneth projection of the actual cup square
recovers the signed exterior-square tensor after cup comparison. -/
theorem product_kunneth_22_cup_square
    {A : ExteriorSquare.AbelianVariety} {H : HodgeOne A} (C : CupComparison A H)
    (b : Basis FactorWord ℚ (A.variety.rationalCohomology 1)) (P : FactorWord → FactorWord → ℚ) :
    let X := abelianSpace A
    let f : TopCat.of (X × X) ⟶ X := TopCat.prodFst
    let g : TopCat.of (X × X) ⟶ X := TopCat.prodSnd
    let mixed := ∑ p : FactorWord × FactorWord, P p.1 p.2 •
      externalCup f g 1 1 (b p.1 ⊗ₜ[ℚ] b p.2)
    abelianKunnethProjection22 A (singularCohomologyCup (TopCat.of (X × X)) 2 2 mixed mixed) =
      TensorProduct.map (C.rational 2).toLinearMap (C.rational 2).toLinearMap
        (MixedDivisorSquare.square b P) := by
  dsimp only
  rw [cup_square_eq_external_of_exterior_square C TopCat.prodFst TopCat.prodSnd b P, abelianKunnethProjection22,
    ExternalKunneth.projection_externalCup]

/-- The middle Künneth projection followed by the inverse cup comparison
and the matrix in the normalized exterior embeddings. -/
def projectedExteriorMatrix {A : ExteriorSquare.AbelianVariety} {H : HodgeOne A}
    (C : CupComparison A H) (b : Basis FactorWord ℚ (A.variety.rationalCohomology 1)) :
    Betti (TopCat.of (abelianSpace A × abelianSpace A)) 4 →ₗ[ℚ] FourfoldMatrix ℚ :=
  (MixedDivisorSquare.exteriorPairMatrix b).comp
    ((TensorProduct.map (C.rational 2).symm.toLinearMap (C.rational 2).symm.toLinearMap).comp
      (abelianKunnethProjection22 A))

/-- The projected matrix of the actual cup square is the matrix of the
signed exterior-square tensor. -/
theorem product_kunneth_22_cup_square_matrix
    {A : ExteriorSquare.AbelianVariety} {H : HodgeOne A} (C : CupComparison A H)
    (b : Basis FactorWord ℚ (A.variety.rationalCohomology 1)) (P : FactorWord → FactorWord → ℚ) :
    let X := abelianSpace A
    let f : TopCat.of (X × X) ⟶ X := TopCat.prodFst
    let g : TopCat.of (X × X) ⟶ X := TopCat.prodSnd
    let mixed := ∑ p : FactorWord × FactorWord, P p.1 p.2 •
      externalCup f g 1 1 (b p.1 ⊗ₜ[ℚ] b p.2)
    projectedExteriorMatrix C b (singularCohomologyCup (TopCat.of (X × X)) 2 2 mixed mixed) =
      MixedDivisorSquare.exteriorPairMatrix b (MixedDivisorSquare.square b P) := by
  have cancel (z : (⋀[ℚ]^2 (A.variety.rationalCohomology 1)) ⊗[ℚ]
        (⋀[ℚ]^2 (A.variety.rationalCohomology 1))) :
      TensorProduct.map (C.rational 2).symm.toLinearMap (C.rational 2).symm.toLinearMap
        (TensorProduct.map (C.rational 2).toLinearMap (C.rational 2).toLinearMap z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a d => simp
    | add a d ha hd => simp [map_add, ha, hd]
  dsimp only
  rw [projectedExteriorMatrix, LinearMap.comp_apply, LinearMap.comp_apply,
    product_kunneth_22_cup_square C b P, cancel]

/-- For the split product-polarization coefficients, this is the matrix of
the actual Betti cup square after the middle Künneth projection. -/
theorem product_kunneth_22_polarization_square_matrix
    {A : ExteriorSquare.AbelianVariety} {H : HodgeOne A} (C : CupComparison A H)
    (b : Basis FactorWord ℚ (A.variety.rationalCohomology 1)) (c : ℚ) :
    let X := abelianSpace A
    let f : TopCat.of (X × X) ⟶ X := TopCat.prodFst
    let g : TopCat.of (X × X) ⟶ X := TopCat.prodSnd
    let P : Matrix FactorWord FactorWord ℚ := c • factorMatrix (fun _ => omegaMatrix (k := ℚ))
    let mixed := ∑ p : FactorWord × FactorWord, P p.1 p.2 •
      externalCup f g 1 1 (b p.1 ⊗ₜ[ℚ] b p.2)
    projectedExteriorMatrix C b (singularCohomologyCup (TopCat.of (X × X)) 2 2 mixed mixed) =
      -(c ^ 2 • ((gramMatrix : FourfoldMatrix ℚ) * exteriorProjector)) := by
  exact (product_kunneth_22_cup_square_matrix C b _).trans
    (MixedDivisorSquare.square_scaled_product_polarization_matrix b c)

#print axioms cup_square_eq_external_of_exterior_square
#print axioms product_kunneth_22_cup_square
#print axioms product_kunneth_22_polarization_square_matrix

end

end Mumford.ActualDivisorSquare
