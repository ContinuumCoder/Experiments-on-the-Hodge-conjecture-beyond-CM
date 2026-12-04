import MumfordUpstream.NativeRationalLabelProjector
import Mumford.LabelProjectors

/-! # The distinct triple in the actual third exterior cube -/

namespace Mumford.AbelianProducts

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.GeometricCorrespondences
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

open Classical in
/-- The actual rational correspondence selecting three distinct
embedding labels among three indicated geometric factors of the product. -/
theorem exists_three_distinct_label_cycle (m : ℕ) (A : Fin (m + 1) → AbelianVariety)
    {L ι : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ L) (S : Finset (Fin (m + 1))) (ρ : ∀ i ∈ S, L →ₐ[ℚ] RationalGroupEnd (A i))
    (p q r : S) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (n : ℕ)
    (hn : m + 1 + n = 2 * (finiteProduct m A).variety.complexDimension) :
    let X := (finiteProduct m A).variety
    ∃ z : RationalDimensionCycle (nativeProduct X X) X.complexDimension,
      ∀ (K : Type*) [Field K] [Algebra ℚ K] [IsAlgClosed K]
        (σ : Fin (m + 1) → L →ₐ[ℚ] K) (v : ∀ i, K ⊗[ℚ] (A i).variety.rationalCohomology 1),
        (∀ i hi a, (MulOpposite.unop (rationalGroupEndH1 (A i) (ρ i hi a))).baseChange K (v i) = σ i a • v i) →
        (rationalGradedCycleAction (nativeProductFst X X) (nativeProductSnd X X) X.complexDimension
          (m + 1) (m + 1) n (by
            have h' : m + 1 + n = 2 * X.complexDimension := hn
            rw [nativeProduct_dim]
            omega) hn z).baseChange K (nativeH1ProductClass K m A v) =
          if Function.Injective (fun j : Fin 3 => σ (![p, q, r] j)) then nativeH1ProductClass K m A v else 0 := by
  let P : Fin 3 → S := ![p, p, q]
  let Q : Fin 3 → S := ![q, r, r]
  have h : ∀ e, P e ≠ Q e := by
    intro e
    fin_cases e
    · exact hpq
    · exact hpr
    · exact hqr
  obtain ⟨z, hz⟩ := exists_distinct_labels_cycle m A b S ρ P Q h n hn
  refine ⟨z, ?_⟩
  intro K _ _ _ σ v hv
  rw [hz K σ v hv, Fin.prod_univ_three]
  have hinj : Function.Injective (fun j : Fin 3 => σ (![p, q, r] j)) ↔
      σ p ≠ σ q ∧ σ p ≠ σ r ∧ σ q ≠ σ r :=
    Mumford.LabelProjectors.injective_iff_three_ne _
  by_cases ht : Function.Injective (fun j : Fin 3 => σ (![p, q, r] j))
  · obtain ⟨h₁, h₂, h₃⟩ := hinj.mp ht
    simp [P, Q, ht, h₁, h₂, h₃]
  · rw [if_neg ht]
    by_cases h₁ : σ p = σ q
    · simp [P, Q, h₁]
    by_cases h₂ : σ p = σ r
    · simp [P, Q, h₂]
    by_cases h₃ : σ q = σ r
    · simp [P, Q, h₃]
    exact (ht (hinj.mpr ⟨h₁, h₂, h₃⟩)).elim

#print axioms exists_three_distinct_label_cycle

end

end Mumford.AbelianProducts
