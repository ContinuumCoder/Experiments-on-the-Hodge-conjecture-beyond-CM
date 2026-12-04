import Mumford.CubicToricCechFarkas

/-! Character lattices of the affine monomial charts and their
localizations at common faces. -/

namespace Mumford.Cubic.Toric

open Matrix
open scoped Matrix

abbrev LatticeCharacter := Fin 5 → ℤ

noncomputable section
set_option maxHeartbeats 5200000

def chartCharacterPowers (a : Fin 29) (u : LatticeCharacter) : Fin 5 → ℤ :=
  chartMatrix a *ᵥ u

def chartCharacterOfPowers (a : Fin 29) (z : Fin 5 → ℤ) : LatticeCharacter :=
  chartInverse a *ᵥ z

theorem chartCharacterPowers_characterOfPowers (a : Fin 29) (z : Fin 5 → ℤ) :
    chartCharacterPowers a (chartCharacterOfPowers a z) = z := by
  rw [chartCharacterPowers,chartCharacterOfPowers,mulVec_mulVec,chartMatrix_mul_inverse,one_mulVec]

theorem chartCharacterOfPowers_characterPowers (a : Fin 29) (u : LatticeCharacter) :
    chartCharacterOfPowers a (chartCharacterPowers a u) = u := by
  have h : chartInverse a * chartMatrix a = 1 := mul_eq_one_comm.mp (chartMatrix_mul_inverse a)
  rw [chartCharacterOfPowers,chartCharacterPowers,mulVec_mulVec,h,one_mulVec]

theorem chartCharacterPowers_eq_pairing (a : Fin 29) (u : LatticeCharacter) (i : Fin 5) :
    chartCharacterPowers a u i = characterPairing u ((chart a).point i) := by
  unfold chartCharacterPowers characterPairing Matrix.mulVec dotProduct
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

def faceCharacterLattice (a : Fin 29) (S : Finset (Fin 5)) (k : Fin 5) (u : LatticeCharacter) : Prop :=
  ∀ i ∈ S, rayThreshold k ((chart a).point i) ≤ chartCharacterPowers a u i

def localizationCharacter (a : Fin 29) (S : Finset (Fin 5)) : LatticeCharacter :=
  chartCharacterOfPowers a (fun i => if i ∈ S then 0 else 1)

theorem chartCharacterPowers_localization (a : Fin 29) (S : Finset (Fin 5)) :
    chartCharacterPowers a (localizationCharacter a S) = fun i => if i ∈ S then 0 else 1 :=
  chartCharacterPowers_characterOfPowers a _

/-- Adding a multiple of the character of the coordinate product being
inverted leaves every retained coordinate exponent fixed. It increases
all discarded coordinate exponents by the same integer. -/
theorem chartCharacterPowers_shift (a : Fin 29) (S : Finset (Fin 5)) (u : LatticeCharacter) (n : ℕ) (i : Fin 5) :
    chartCharacterPowers a (fun j => u j + (n : ℤ)*localizationCharacter a S j) i =
      chartCharacterPowers a u i + (n : ℤ)*(if i ∈ S then 0 else 1) := by
  calc
    _ = chartCharacterPowers a u i + (n : ℤ)*chartCharacterPowers a (localizationCharacter a S) i := by
      simp only [chartCharacterPowers,mulVec,dotProduct,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [chartCharacterPowers_localization]

/-- The Laurent monomials on the localizing open are exactly the
localized monomials from the affine chart, including the divisor
thresholds for the four-form component. -/
theorem faceCharacterLattice_iff_localize (a : Fin 29) (S : Finset (Fin 5)) (k : Fin 5) (u : LatticeCharacter) :
    faceCharacterLattice a S k u ↔
      ∃ n : ℕ, faceCharacterLattice a Finset.univ k (fun j => u j + (n : ℤ)*localizationCharacter a S j) := by
  constructor
  · intro hu
    let delta (i : Fin 5) := rayThreshold k ((chart a).point i) - chartCharacterPowers a u i
    let n := ∑ i, (delta i).toNat
    refine ⟨n,fun i _ => ?_⟩
    rw [chartCharacterPowers_shift]
    by_cases hi : i ∈ S
    · simpa [hi] using hu i hi
    · rw [if_neg hi,mul_one]
      have hn := Finset.single_le_sum (f := fun j => (delta j).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      have hn' : (Int.toNat (delta i) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      dsimp [delta] at hn'
      omega
  · rintro ⟨n,hn⟩ i hi
    have h := hn i (Finset.mem_univ i)
    rw [chartCharacterPowers_shift] at h
    simpa [hi] using h

def overlapFace (a b : Fin 29) : Finset (Fin 5) :=
  Finset.univ.filter (fun i => rayInChart ((chart a).point i) b)

private theorem mem_overlapFace (a b : Fin 29) (i : Fin 5) :
    i ∈ overlapFace a b ↔ rayInChart ((chart a).point i) b := by simp [overlapFace]

/-- Both charts impose literally the same character inequalities on
their common face. In particular the localization models preserve
the same Laurent monomials. -/
theorem overlapCharacterLattice_eq (a b : Fin 29) (u : LatticeCharacter) (k : Fin 5) :
    faceCharacterLattice a (overlapFace a b) k u ↔ faceCharacterLattice b (overlapFace b a) k u := by
  constructor
  · intro h j hj
    obtain ⟨i,hi⟩ := (mem_overlapFace b a j).mp hj
    have hA := h i ((mem_overlapFace a b i).mpr ⟨j,hi.symm⟩)
    rwa [chartCharacterPowers_eq_pairing,← hi,← chartCharacterPowers_eq_pairing] at hA
  · intro h i hi
    obtain ⟨j,hj⟩ := (mem_overlapFace a b i).mp hi
    have hB := h j ((mem_overlapFace b a j).mpr ⟨i,hj.symm⟩)
    rwa [chartCharacterPowers_eq_pairing,← hj,← chartCharacterPowers_eq_pairing] at hB

#print axioms faceCharacterLattice_iff_localize
#print axioms overlapCharacterLattice_eq

end
end Mumford.Cubic.Toric
