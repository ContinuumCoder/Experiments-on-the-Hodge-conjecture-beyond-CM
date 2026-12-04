import MumfordUpstream.CyclicPeriodPrimitiveIntervalGram

/-! For the norm class, the off-diagonal phases of lifted intervals
cancel in pairs. -/

namespace Mumford.TwistedPairing

variable {R : Type*} [CommRing R]

/-- A tridiagonal determinant uses the diagonal entries and the product
of each pair of opposite entries. -/
theorem det_tridiagonal_eq_of_adjacent_products (d u l u' l' : ℕ → R) (n : ℕ)
    (h : ∀ j, u j * l j = u' j * l' j) :
    (tridiagonal d u l n).det = (tridiagonal d u' l' n).det := by
  induction n using Nat.twoStepInduction generalizing d u l u' l' with
  | zero => simp
  | one => simp [tridiagonal]
  | more n ih₀ ih₁ =>
    rw [det_tridiagonal,det_tridiagonal,h 0]
    rw [ih₁ _ _ _ _ _ (fun j => h (j + 1)), ih₀ _ _ _ _ _ (fun j => h (j + 2))]

/-- A matrix with the prescribed band need only match the adjacent
products of the interval model. Its individual adjacent entries may
use a different choice of lifted sheet. -/
theorem det_eq_of_banded_entries {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (d u l : ℕ → R)
    (hdiag : ∀ i : Fin n, M i i = d i)
    (hpair : ∀ i j : Fin n, j.val = i.val + 1 → M i j * M j i = u i * l i)
    (hband : ∀ i j : Fin n, i.val + 1 < j.val ∨ j.val + 1 < i.val → M i j = 0) :
    M.det = (tridiagonal d u l n).det := by
  let U (i : ℕ) := if h : i + 1 < n then M ⟨i, by omega⟩ ⟨i + 1, h⟩ else u i
  let L (i : ℕ) := if h : i + 1 < n then M ⟨i + 1, h⟩ ⟨i, by omega⟩ else l i
  have hEntry : M = tridiagonal d U L n := by
    ext i j
    change M i j = if i.val = j.val then d i
      else if j.val = i.val + 1 then U i
      else if i.val = j.val + 1 then L j else 0
    split_ifs with h₀ h₁ h₂
    · obtain rfl : i = j := Fin.ext h₀
      exact hdiag i
    · have h : i.val + 1 < n := h₁ ▸ j.isLt
      have hj : (⟨i.val + 1, h⟩ : Fin n) = j := Fin.ext h₁.symm
      dsimp only [U]
      rw [dif_pos h,hj]
    · have h : j.val + 1 < n := h₂ ▸ i.isLt
      have hi : (⟨j.val + 1, h⟩ : Fin n) = i := Fin.ext h₂.symm
      dsimp only [L]
      rw [dif_pos h,hi]
    · exact hband i j (by omega)
  rw [hEntry]
  apply det_tridiagonal_eq_of_adjacent_products
  intro j
  by_cases h : j + 1 < n
  · dsimp only [U,L]
    rw [dif_pos h,dif_pos h]
    exact hpair ⟨j,by omega⟩ ⟨j + 1,h⟩ rfl
  · dsimp only [U,L]
    rw [dif_neg h,dif_neg h]

#print axioms det_eq_of_banded_entries

end Mumford.TwistedPairing

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField

noncomputable section

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
  (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

/-- To obtain the norm class it suffices to compare the determinants
after duality and one nonzero rational scaling. Full equality of the
matrices is unnecessary. -/
theorem compactPrimitiveHermitianGram_norm_of_scaled_determinant
    (v : Basis (Fin 6) (PrimitiveDeckField b) (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range)
    (c : ℚ) (hc : c ≠ 0)
    (h : (compactPrimitiveHermitianGram b p hp ζ hζ v).det =
      (algebraMap ℚ (PrimitiveDeckField b) c) ^ 6 * ((primitiveIntervalHermitianMatrix b).det)⁻¹) :
    NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ v) := by
  let D := algebraMap ℚ (PrimitiveDeckField b) c • (primitiveIntervalHermitianMatrix b)ᵀ⁻¹
  have hDet : D.det = (compactPrimitiveHermitianGram b p hp ζ hζ v).det := by
    rw [h]
    simp only [D,det_smul,Fintype.card_fin,det_nonsing_inv,det_transpose,Ring.inverse_eq_inv]
  obtain ⟨a,ha,haD⟩ := (negativeDeterminantIsNorm_rationalScale b _ c hc).mp
    ((negativeDeterminantIsNorm_dual b _).mp (primitiveIntervalHermitian_negativeDetNorm b))
  exact ⟨a,ha,haD.trans (congrArg Neg.neg hDet)⟩

#print axioms compactPrimitiveHermitianGram_norm_of_scaled_determinant

end

end MumfordUpstream.CyclicPeriodCompactCurve
