import Mumford.DoubleSolidSplitLines
import Mathlib.Algebra.Polynomial.Degree.Support

/-! Splitting lines for the pencil of two products of four incidence
forms. The direction is an actual complex vector and the lifted line is
given by a polynomial section of the double cover. -/

namespace Mumford.DoubleSolidSplitLines

open MvPolynomial
open scoped Polynomial

noncomputable section

private abbrev P := MvPolynomial (Fin 3) ℂ

def pencilInDirection {R : Type*} [CommRing R] (c₀ c₁ : R)
    (x₀ x₁ d₀ d₁ : Fin 4 → R) : R[X] :=
  Polynomial.C c₀ * (∏ i, (Polynomial.C (x₀ i) + Polynomial.C (d₀ i) * Polynomial.X)) +
    Polynomial.C c₁ * (∏ i, (Polynomial.C (x₁ i) + Polynomial.C (d₁ i) * Polynomial.X))

private theorem fourFactors_natDegree {R : Type*} [CommRing R] (c : R) (x d : Fin 4 → R) :
    (Polynomial.C c * ∏ i, (Polynomial.C (x i) + Polynomial.C (d i) * Polynomial.X)).natDegree ≤ 4 := by
  let F (i : Fin 4) := Polynomial.C (x i) + Polynomial.C (d i) * Polynomial.X
  have h (i : Fin 4) : (F i).natDegree ≤ 1 := by
    dsimp only [F]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C, zero_add]
        using Polynomial.natDegree_X_le)
  have hd : (∏ i, F i).natDegree ≤ 4 := calc
    _ ≤ ∑ i, (F i).natDegree := Polynomial.natDegree_prod_le Finset.univ F
    _ ≤ ∑ _ : Fin 4, (1 : ℕ) := Finset.sum_le_sum (f := fun i => (F i).natDegree) (fun i _ => h i)
    _ = 4 := by simp
  change (Polynomial.C c * ∏ i, F i).natDegree ≤ 4
  exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C, zero_add] using hd)

private theorem pencilInDirection_natDegree {R : Type*} [CommRing R] (c₀ c₁ : R)
    (x₀ x₁ d₀ d₁ : Fin 4 → R) : (pencilInDirection c₀ c₁ x₀ x₁ d₀ d₁).natDegree ≤ 4 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (fourFactors_natDegree _ _ _) (fourFactors_natDegree _ _ _))

private theorem map_pencilInDirection {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (c₀ c₁ : R) (x₀ x₁ d₀ d₁ : Fin 4 → R) :
    (pencilInDirection c₀ c₁ x₀ x₁ d₀ d₁).map g =
      pencilInDirection (g c₀) (g c₁) (g ∘ x₀) (g ∘ x₁) (g ∘ d₀) (g ∘ d₁) := by
  change Polynomial.mapRingHom g (pencilInDirection c₀ c₁ x₀ x₁ d₀ d₁) = _
  simp only [pencilInDirection, map_add, map_mul, map_prod, Polynomial.coe_mapRingHom,
    Polynomial.map_C, Polynomial.map_X, Function.comp_apply]

private theorem pencilInDirection_zero {R : Type*} [CommRing R] (c₀ c₁ : R) (x₀ x₁ : Fin 4 → R) :
    pencilInDirection c₀ c₁ x₀ x₁ 0 0 = Polynomial.C (c₀ * (∏ i, x₀ i) + c₁ * (∏ i, x₁ i)) := by
  simp [pencilInDirection, map_add, map_mul, map_prod]

private theorem pencilInDirection_constantCoeff {R : Type*} [CommRing R] (c₀ c₁ : R)
    (x₀ x₁ d₀ d₁ : Fin 4 → R) :
    (pencilInDirection c₀ c₁ x₀ x₁ d₀ d₁).coeff 0 = c₀ * (∏ i, x₀ i) + c₁ * (∏ i, x₁ i) := by
  change Polynomial.constantCoeff (pencilInDirection c₀ c₁ x₀ x₁ d₀ d₁) = _
  simp only [pencilInDirection, map_add, map_mul, map_prod]
  simp

/-- Through each point outside the branch divisor in a chart of the
quartic pencil there is a nonconstant line whose pullback double cover
has a polynomial section through the chosen point. The `d` polynomials
are the linear parts of the eight incidence forms on the direction space. -/
theorem exists_split_pencil_line (a c₀ c₁ : ℂ) (ha : a ≠ 0) (x₀ x₁ : Fin 4 → ℂ)
    (d₀ d₁ : Fin 4 → P) (hd₀ : ∀ i, eval 0 (d₀ i) = 0) (hd₁ : ∀ i, eval 0 (d₁ i) = 0)
    (hx : c₀ * (∏ i, x₀ i) + c₁ * (∏ i, x₁ i) = a ^ 2) :
    ∃ (v : Fin 3 → ℂ) (u w : ℂ), v ≠ 0 ∧
      pencilInDirection c₀ c₁ x₀ x₁ (fun i => eval v (d₀ i)) (fun i => eval v (d₁ i)) =
        (Polynomial.C a + Polynomial.C u * Polynomial.X + Polynomial.C w * Polynomial.X ^ 2) ^ 2 := by
  let F : Polynomial P := pencilInDirection (C c₀) (C c₁) (C ∘ x₀) (C ∘ x₁) d₀ d₁
  have he (v : Fin 3 → ℂ) : F.map (eval v) = pencilInDirection c₀ c₁ x₀ x₁
      (fun i => eval v (d₀ i)) (fun i => eval v (d₁ i)) := by
    rw [show F = _ from rfl, map_pencilInDirection]
    simp only [eval_C, Function.comp_def]
  have hz : F.map (eval 0) = Polynomial.C (a ^ 2) := by
    rw [he, show (fun i => eval 0 (d₀ i)) = 0 from funext hd₀,
      show (fun i => eval 0 (d₁ i)) = 0 from funext hd₁, pencilInDirection_zero, hx]
  have hcoeff (n : ℕ) (hn : n ≠ 0) : eval 0 (F.coeff n) = 0 := by
    rw [← Polynomial.coeff_map, hz, Polynomial.coeff_C, ite_eq_right hn]
  have hcoeff₀ : F.coeff 0 = C (a ^ 2) := by
    rw [show F = _ from rfl, pencilInDirection_constantCoeff]
    simpa only [← map_prod, ← map_add, ← map_mul, Function.comp_apply] using congrArg C hx
  obtain ⟨v,u,w,hv,hs⟩ := exists_split_quartic_direction a ha (F.coeff 1) (F.coeff 2)
    (F.coeff 3) (F.coeff 4) (hcoeff 1 (by decide)) (hcoeff 2 (by decide))
    (hcoeff 3 (by decide)) (hcoeff 4 (by decide))
  refine ⟨v,u,w,hv,?_⟩
  rw [← he v, Polynomial.as_sum_range_C_mul_X_pow' _ (n := 5)
    ((Polynomial.natDegree_map_le : (F.map (eval v)).natDegree ≤ F.natDegree).trans_lt
      ((pencilInDirection_natDegree _ _ _ _ _ _).trans_lt (by decide : 4 < 5)))]
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.coeff_map,
    hcoeff₀, eval_C, pow_zero, mul_one, pow_one] using hs

#print axioms exists_split_pencil_line

end
end Mumford.DoubleSolidSplitLines
