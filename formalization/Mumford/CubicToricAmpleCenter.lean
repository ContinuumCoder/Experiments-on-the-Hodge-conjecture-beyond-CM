import Mumford.CubicToricAmpleIdeal
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Division

/-! The Rees center is supported at the Newton origin and determined
by a single finite jet. -/

namespace Mumford.Cubic.Toric

open MvPolynomial

noncomputable section
set_option maxHeartbeats 7100000
set_option maxRecDepth 18000

abbrev newtonOriginIdeal : Ideal NewtonAmbientRing := idealOfVars (Fin 5) ℂ

def ampleAxisPower : Fin 5 → ℕ := ![11,20,21,21,21]

def ampleAxisVertex : Fin 5 → Fin 29 := ![9,23,25,27,20]

private theorem ampleAxisExponent (i j : Fin 5) :
    (ampleVertexCharacter (ampleAxisVertex i) j).toNat = Finsupp.single i (ampleAxisPower i) j := by
  fin_cases i <;> fin_cases j <;> simp [ampleVertexCharacter,ampleAxisVertex,ampleAxisPower]

theorem ampleAxisPower_mem (i : Fin 5) : X i ^ ampleAxisPower i ∈ ampleMonomialIdeal := by
  rw [X_pow_eq_monomial]
  have h := ampleGeneratorMonomial_mem (.inl (ampleAxisVertex i))
  change monomial (Finsupp.equivFunOnFinite.symm
    (fun j => (ampleVertexCharacter (ampleAxisVertex i) j).toNat)) (1 : ℂ) ∈ ampleMonomialIdeal at h
  have he : Finsupp.equivFunOnFinite.symm
      (fun j => (ampleVertexCharacter (ampleAxisVertex i) j).toNat) =
        Finsupp.single i (ampleAxisPower i) := Finsupp.ext (ampleAxisExponent i)
  rwa [he] at h

private theorem ampleGeneratorCharacter_pos (g : AmpleGeneratorIndex) :
    ∃ j : Fin 5, 0 < ampleGeneratorCharacter g j := by
  revert g
  decide

theorem ampleMonomialIdeal_le_origin : ampleMonomialIdeal ≤ newtonOriginIdeal := by
  apply Ideal.span_le.mpr
  rintro _ ⟨g,rfl⟩
  obtain ⟨i,hi⟩ := ampleGeneratorCharacter_pos g
  let d := Finsupp.equivFunOnFinite.symm (fun j => (ampleGeneratorCharacter g j).toNat)
  change monomial d 1 ∈ newtonOriginIdeal
  rw [← pow_one newtonOriginIdeal]
  apply (monomial_mem_pow_idealOfVars_iff 1 d one_ne_zero).mpr
  have hd := Finsupp.le_degree i d
  change (ampleGeneratorCharacter g i).toNat ≤ d.degree at hd
  omega

private theorem axisPower_le_of_large_degree (d : Fin 5 →₀ ℕ) (h : 90 ≤ d.degree) :
    ∃ i, ampleAxisPower i ≤ d i := by
  by_contra! hn
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => show d i ≤ ampleAxisPower i - 1 by exact Nat.le_sub_one_of_lt (hn i))
  have hnum : (∑ i : Fin 5, (ampleAxisPower i - 1)) = 89 := by decide
  rw [← Finsupp.degree_eq_sum,hnum] at hsum
  omega

/-- The exact pure powers displayed in the vertex set suffice to
enclose the center between two powers of the origin ideal. -/
theorem originIdeal_pow_le_ampleMonomialIdeal : newtonOriginIdeal^90 ≤ ampleMonomialIdeal := by
  rw [pow_idealOfVars_eq_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨d,hd,rfl⟩
  change d.degree = 90 at hd
  obtain ⟨i,hi⟩ := axisPower_le_of_large_degree d (by omega)
  refine Ideal.mem_of_dvd _ ?_ (ampleAxisPower_mem i)
  rw [X_pow_eq_monomial,monomial_dvd_monomial]
  refine ⟨Or.inr ?_,dvd_refl (1 : ℂ)⟩
  intro j
  by_cases h : j = i
  · simpa [h] using hi
  · simp [Finsupp.single_eq_of_ne h]

theorem ampleMonomialIdeal_radical : ampleMonomialIdeal.radical = newtonOriginIdeal.radical := by
  apply le_antisymm (Ideal.radical_mono ampleMonomialIdeal_le_origin)
  simpa only [Ideal.radical_pow newtonOriginIdeal (by decide : 90 ≠ 0)] using
    Ideal.radical_mono originIdeal_pow_le_ampleMonomialIdeal

#print axioms originIdeal_pow_le_ampleMonomialIdeal
#print axioms ampleMonomialIdeal_radical

end
end Mumford.Cubic.Toric
