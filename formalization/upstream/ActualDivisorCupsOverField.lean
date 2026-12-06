import MumfordUpstream.ActualExteriorPowers
import MumfordUpstream.ActualDivisorSquare
import MumfordUpstream.MixedKunnethCoefficientCup

/-! # The split-coefficient exterior comparison for divisor cups -/

namespace Mumford.ActualDivisorSquare

open Module OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Mumford.ExteriorTensor Mumford.MixedKunnethCoefficientCup
open Mumford.ExteriorSquare (AbelianVariety HodgeOne CupComparison FactorWord factorMatrix)
open Mumford.ExteriorInvariants (FourfoldMatrix exteriorProjector)
open Mumford.BalancedInvariants
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 4096

variable {K : Type*} [Field K] [Algebra ℚ K]
  {A : AbelianVariety} {H : HodgeOne A} {ι : Type*} [LinearOrder ι]

private abbrev P (A : AbelianVariety) := Betti.Scheme.schemePointSpace A.toOver

private theorem update_pair_zero {V : Type*} (a b c : V) :
    Function.update (![a, b] : Fin 2 → V) 0 c = ![c, b] := by
  funext i
  fin_cases i <;> simp [Function.update]

private theorem update_pair_one {V : Type*} (a b c : V) :
    Function.update (![a, b] : Fin 2 → V) 1 c = ![a, c] := by
  funext i
  fin_cases i <;> simp [Function.update]

/-- In an arbitrary splitting-field basis the scalar-extended cup of two
degree-one classes is the actual exterior comparison of their wedge. -/
theorem coefficientBettiCup_eq_wedge (C : CupComparison A H)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1)) (u v : extendedH1 K A) :
    coefficientBettiCup K (P A) 1 1 u v =
      abelianScalarExterior C 2 b (exteriorPower.ιMulti K 2 ![u, v]) := by
  let E := abelianScalarExterior (K := K) C 2 b
  let W := (exteriorPower.ιMulti K 2 (M := extendedH1 K A)).toMultilinearMap
  let w (x y : extendedH1 K A) := W ![x, y]
  change coefficientBettiCup K (P A) 1 1 u v = E (w u v)
  have ha₀ (x x' y) : w (x + x') y = w x y + w x' y := by
    simpa only [w, update_pair_zero] using W.map_update_add ![x, y] 0 x x'
  have ha₁ (x y y') : w x (y + y') = w x y + w x y' := by
    simpa only [w, update_pair_one] using W.map_update_add ![x, y] 1 y y'
  have hs₀ (s : K) (x y) : w (s • x) y = s • w x y := by
    simpa only [w, update_pair_zero, RingHom.id_apply] using W.map_update_smul ![x, y] 0 s x
  have hs₁ (s : K) (x y) : w x (s • y) = s • w x y := by
    simpa only [w, update_pair_one, RingHom.id_apply] using W.map_update_smul ![x, y] 1 s y
  have hR (x y : A.variety.rationalCohomology 1) :
      E (w ((1 : K) ⊗ₜ[ℚ] x) ((1 : K) ⊗ₜ[ℚ] y)) =
        (1 : K) ⊗ₜ[ℚ] Products.CupCohomology.singularCohomologyCup (P A) 1 1 x y := by
    have h : (![ (1 : K) ⊗ₜ[ℚ] x, (1 : K) ⊗ₜ[ℚ] y ] : Fin 2 → extendedH1 K A) =
        fun i => (1 : K) ⊗ₜ[ℚ] ((![x, y] : Fin 2 → A.variety.rationalCohomology 1) i) := by
      funext i
      fin_cases i <;> rfl
    change E (exteriorPower.ιMulti K 2 ![(1 : K) ⊗ₜ[ℚ] x, (1 : K) ⊗ₜ[ℚ] y]) = _
    rw [h]
    dsimp only [E]
    rw [abelianScalarExterior, LinearEquiv.trans_apply, exteriorBaseChange_wedge,
      LinearEquiv.baseChange_tmul, C.wedge, rationalH1Cup_two]
    rfl
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, ha₀, hx, hy]
  | tmul s x =>
    induction v using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, ha₁, hy, hy']
    | tmul t y =>
      have hscale (r : K) (a : A.variety.rationalCohomology 1) :
          r ⊗ₜ[ℚ] a = r • ((1 : K) ⊗ₜ[ℚ] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [coefficientBettiCup_tmul, hscale s x, hscale t y, hs₀, hs₁, map_smul, map_smul, hR,
        smul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem mixedKunnethProduct_weighted_square (A : AbelianVariety)
    {j : Type*} [Fintype j] (r : j → K) (u v : j → extendedH1 K A) :
    letI := abelian_homology_finite A
    let z := ∑ i, r i • (u i ⊗ₜ[K] v i)
    coefficientMixedKunnethProduct K (P A) (P A) z z =
      -∑ i, ∑ h, (r i * r h) • ((coefficientBettiCup K (P A) 1 1 (u i) (u h)) ⊗ₜ[K]
        coefficientBettiCup K (P A) 1 1 (v i) (v h)) := by
  dsimp only
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    coefficientMixedKunnethProduct_tmul, smul_smul]
  rw [Finset.sum_comm]
  let T (i h : j) :=
    (r i * r h) • ((coefficientBettiCup K (P A) 1 1 (u i) (u h)) ⊗ₜ[K]
      coefficientBettiCup K (P A) 1 1 (v i) (v h))
  calc
    _ = ∑ i, ∑ h, -T i h := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro h _
      simp only [T, mul_comm (r h) (r i)]
      exact smul_neg (r i * r h)
        ((coefficientBettiCup K (P A) 1 1 (u i) (u h)) ⊗ₜ[K]
          coefficientBettiCup K (P A) 1 1 (v i) (v h))
    _ = ∑ i, -(∑ h, T i h) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_neg_distrib (T i)
    _ = -(∑ i, ∑ h, T i h) := Finset.sum_neg_distrib (fun i => ∑ h, T i h)

/-- The square of a mixed class over the splitting field is the signed
exterior-square tensor in the actual middle rational Betti components
after extending their coefficients. -/
theorem coefficientMixedKunnethProduct_eq_exterior_square
    (C : CupComparison A H) (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A)) (r : FactorWord → FactorWord → K) :
    letI := abelian_homology_finite A
    let z := ∑ p : FactorWord × FactorWord, r p.1 p.2 • (b p.1 ⊗ₜ[K] b p.2)
    let L := (abelianScalarExterior (K := K) C 2 b₀).toLinearMap
    coefficientMixedKunnethProduct K (P A) (P A) z z =
      TensorProduct.map L L (MixedDivisorSquare.square b (Matrix.of r)) := by
  dsimp only
  rw [mixedKunnethProduct_weighted_square]
  let L := (abelianScalarExterior (K := K) C 2 b₀).toLinearMap
  let s := ∑ a : Mumford.ExteriorInvariants.FourfoldWord, ∑ c : Mumford.ExteriorInvariants.FourfoldWord,
    (r (fun l => a l 0) (fun l => c l 0) * r (fun l => a l 1) (fun l => c l 1)) •
      (exteriorPower.ιMulti K 2 (fun i => b (fun l => a l i)) ⊗ₜ[K]
        exteriorPower.ιMulti K 2 (fun i => b (fun l => c l i)))
  let F := TensorProduct.map L L
  have hs : MixedDivisorSquare.square b (Matrix.of r) = -s :=
    MixedDivisorSquare.square_basis_expansion b (Matrix.of r)
  change -_ = F (MixedDivisorSquare.square b (Matrix.of r))
  rw [hs]
  refine Eq.trans (congrArg Neg.neg ?_) (map_neg F s).symm
  simp only [F, s, map_sum, map_smul, TensorProduct.map_tmul, coefficientBettiCup_eq_wedge C b₀]
  let left (p : (FactorWord × FactorWord) × (FactorWord × FactorWord)) :=
    (r p.1.1 p.1.2 * r p.2.1 p.2.2) •
      (L (exteriorPower.ιMulti K 2 ![b p.1.1, b p.2.1]) ⊗ₜ[K]
        L (exteriorPower.ιMulti K 2 ![b p.1.2, b p.2.2]))
  let right (p : Mumford.SlotInvariants.Word (Fin 3) (Fin 2) (Fin 2) ×
      Mumford.SlotInvariants.Word (Fin 3) (Fin 2) (Fin 2)) :=
    (r (fun l => p.1 l 0) (fun l => p.2 l 0) * r (fun l => p.1 l 1) (fun l => p.2 l 1)) •
      (L (exteriorPower.ιMulti K 2 (fun i => b (fun l => p.1 l i))) ⊗ₜ[K]
        L (exteriorPower.ιMulti K 2 (fun i => b (fun l => p.2 l i))))
  refine (Fintype.sum_prod_type left).symm.trans
    ((Fintype.sum_equiv rearrangeMixedIndices left right ?_).trans (Fintype.sum_prod_type right))
  intro p
  have h₀ : (![b p.1.1, b p.2.1] : Fin 2 → extendedH1 K A) =
      fun i => b (fun l => (rearrangeMixedIndices p).1 l i) := by
    funext i
    fin_cases i <;> rfl
  have h₁ : (![b p.1.2, b p.2.2] : Fin 2 → extendedH1 K A) =
      fun i => b (fun l => (rearrangeMixedIndices p).2 l i) := by
    funext i
    fin_cases i <;> rfl
  simp only [left, right, h₀, h₁, rearrangeMixedIndices] <;> rfl

/-- After the actual cup comparison, the product pairing has the
exterior projector matrix, with the Koszul sign and the scalar square. -/
theorem coefficientMixedKunnethProduct_polarization_matrix
    (C : CupComparison A H) (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A)) (c : K) [CharZero K] :
    letI := abelian_homology_finite A
    let r : Matrix FactorWord FactorWord K := c • factorMatrix (fun _ => omegaMatrix (k := K))
    let z := ∑ p : FactorWord × FactorWord, r p.1 p.2 • (b p.1 ⊗ₜ[K] b p.2)
    let L := abelianScalarExterior (K := K) C 2 b₀
    MixedDivisorSquare.exteriorPairMatrix b
      (TensorProduct.map L.symm.toLinearMap L.symm.toLinearMap
        (coefficientMixedKunnethProduct K (P A) (P A) z z)) =
      -(c ^ 2 • ((gramMatrix : FourfoldMatrix K) * exteriorProjector)) := by
  dsimp only
  rw [coefficientMixedKunnethProduct_eq_exterior_square C b₀ b (fun i j => (c • factorMatrix
    (fun _ => omegaMatrix (k := K))) i j)]
  let L := abelianScalarExterior (K := K) C 2 b₀
  have cancel (v : (⋀[K]^2 (extendedH1 K A)) ⊗[K] (⋀[K]^2 (extendedH1 K A))) :
      TensorProduct.map L.symm.toLinearMap L.symm.toLinearMap
        (TensorProduct.map L.toLinearMap L.toLinearMap v) = v := by
    induction v using TensorProduct.inductionOn with
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [cancel]
  exact MixedDivisorSquare.square_scaled_product_polarization_matrix b c

#print axioms coefficientBettiCup_eq_wedge
#print axioms coefficientMixedKunnethProduct_eq_exterior_square
#print axioms coefficientMixedKunnethProduct_polarization_matrix

end

end Mumford.ActualDivisorSquare
