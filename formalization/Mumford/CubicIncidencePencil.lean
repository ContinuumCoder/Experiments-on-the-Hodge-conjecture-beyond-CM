import Mumford.CubicDirectionalDerivative
import Mumford.CubicIncidenceInterpolation

/-!
# Smoothness of the branch equation on the incidence open

The derivative in the pencil parameter forces both products of four
incidence forms to vanish. At most three of the eight factors vanish,
so one product has a unique vanishing factor. A direction separating
that factor from a vanishing factor in the other product gives a
nonzero derivative.
-/

namespace Mumford.Cubic

open TrivSqZeroExt

noncomputable section

def incidenceProduct {R : Type*} [CommRing R] (block : Fin 4 → IncidenceIndex)
    (y : Fin 4 → R) : R :=
  ∏ i, witnessIncidence (block i) y

def incidencePencilEquation {R : Type*} [CommRing R] (s : R) (y : Fin 4 → R) : R :=
  8 * s * incidenceProduct Sum.inl y + (s - 1) * incidenceProduct Sum.inr y

section Dual

variable {K : Type*} [Field K]

theorem witnessIncidence_dual (j : IncidenceIndex) (y v : Fin 4 → K) :
    witnessIncidence j (fun i => dualLift (y i) (v i)) =
      dualLift (witnessIncidence j y) (witnessIncidence j v) := by
  apply TrivSqZeroExt.ext
  · rw [fst_dualLift]
    change (fstHom K K K) (witnessIncidence j (fun i => dualLift (y i) (v i))) = _
    simp [witnessIncidence, map_sum, fstHom_apply]
  · rw [snd_dualLift]
    change (sndHom K K) (witnessIncidence j (fun i => dualLift (y i) (v i))) = _
    simp only [witnessIncidence, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hc : (incidenceRow j i : DualNumber K) = inl (incidenceRow j i : K) :=
      (map_intCast (inlHom K K) (incidenceRow j i)).symm
    rw [hc]
    simp [sndHom_apply, snd_mul, smul_eq_mul]

private theorem incidenceProduct_dual_const (block : Fin 4 → IncidenceIndex) (y : Fin 4 → K) :
    incidenceProduct block (fun i => dualLift (y i) 0) = inl (incidenceProduct block y) := by
  change _ = (inlHom K K) (incidenceProduct block y)
  simp only [incidenceProduct, map_prod, witnessIncidence_dual]
  apply Finset.prod_congr rfl
  intro i _
  have hz : witnessIncidence (block i) (fun _ => (0 : K)) = 0 := by simp [witnessIncidence]
  rw [hz]
  simp [dualLift]

theorem product_lifts_eq_zero (u v : Fin 4 → K) (i : Fin 4) (hu : u i = 0) (hv : v i = 0) :
    (∏ j, dualLift (u j) (v j)) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by simp [dualLift, hu, hv])

theorem product_lifts_snd_ne_zero_of_one (u v : Fin 4 → K) (i : Fin 4)
    (hu : u i = 0) (hv : v i = 1) (hrest : ∀ j, j ≠ i → u j ≠ 0) :
    (∏ j, dualLift (u j) (v j)).snd ≠ 0 := by
  let rest := ∏ j ∈ Finset.univ.erase i, dualLift (u j) (v j)
  have hprod : (∏ j, dualLift (u j) (v j)) = dualLift (u i) (v i) * rest :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have he : rest.fst = ∏ j ∈ Finset.univ.erase i, u j := by
    change (fstHom K K K) rest = _
    simp [rest, map_prod, fstHom_apply]
  rw [hprod, snd_mul, fst_dualLift, snd_dualLift, hu, hv, he, zero_smul,
    op_smul_eq_mul, one_mul, zero_add]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => hrest j (Finset.mem_erase.mp hj).1

end Dual

section CharacteristicZero

variable {K : Type*} [Field K] [CharZero K]

private theorem one_product_has_exactly_one_zero (y : Fin 4 → K) (hy : y ≠ 0)
    (hp : incidenceProduct Sum.inl y = 0) (hq : incidenceProduct Sum.inr y = 0) :
    (∃ i j : Fin 4, witnessIncidence (.inl i) y = 0 ∧ witnessIncidence (.inr j) y = 0 ∧
      ∀ k, k ≠ i → witnessIncidence (.inl k) y ≠ 0) ∨
    (∃ i j : Fin 4, witnessIncidence (.inl i) y = 0 ∧ witnessIncidence (.inr j) y = 0 ∧
      ∀ k, k ≠ j → witnessIncidence (.inr k) y ≠ 0) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hq
  let p := Finset.univ.filter (fun i : Fin 4 => witnessIncidence (.inl i) y = 0)
  let q := Finset.univ.filter (fun i : Fin 4 => witnessIncidence (.inr i) y = 0)
  have hpi : i ∈ p := by
    simp only [p, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hi
  have hqj : j ∈ q := by simp [q, hj]
  have hp0 := (Finset.card_pos.mpr ⟨i, hpi⟩)
  have hq0 := (Finset.card_pos.mpr ⟨j, hqj⟩)
  have hu : p.disjSum q = incidentPlanes y := by
    ext a
    rcases a with a | a <;> simp [p, q, Finset.mem_disjSum]
  have hbound := witnessIncidence_at_most_three y hy
  rw [← hu, Finset.card_disjSum] at hbound
  by_cases hp1 : p.card = 1
  · obtain ⟨i', he⟩ := Finset.card_eq_one.mp hp1
    have heq : i = i' := by simpa [he] using hpi
    refine Or.inl ⟨i, j, hi, hj, fun k hk hzero => ?_⟩
    have hpk : k ∈ p := by
      simp only [p, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hzero
    exact hk (by simpa [he, heq] using hpk)
  · have hq1 : q.card = 1 := by omega
    obtain ⟨j', he⟩ := Finset.card_eq_one.mp hq1
    have heq : j = j' := by simpa [he] using hqj
    refine Or.inr ⟨i, j, hi, hj, fun k hk hzero => ?_⟩
    have hqk : k ∈ q := by simp [q, hzero]
    exact hk (by simpa [he, heq] using hqk)

theorem incidencePencil_has_nonzero_lift (s : K) (hs : s ≠ 0) (hs1 : s ≠ 1)
    (y : Fin 4 → K) (hy : y ≠ 0) :
    ∃ (ds : K) (v : Fin 4 → K),
      incidencePencilEquation (dualLift s ds) (fun i => dualLift (y i) (v i)) ≠ 0 := by
  by_contra! h
  have h8 : (8 : DualNumber K) = inl (8 : K) := by
    exact (map_ofNat (inlHom K K) 8).symm
  have hbase := congrArg (fun d : DualNumber K => d.fst) (h 1 0)
  have hder := congrArg (fun d : DualNumber K => d.snd) (h 1 0)
  simp [incidencePencilEquation, h8, incidenceProduct_dual_const, smul_eq_mul] at hbase hder
  have hq : incidenceProduct Sum.inr y = 0 := by
    linear_combination s * hder - hbase
  have hp : incidenceProduct Sum.inl y = 0 := by
    linear_combination (1 / 8 : K) * (hder - hq)
  rcases one_product_has_exactly_one_zero y hy hp hq with
    ⟨i, j, hi, hj, hrest⟩ | ⟨i, j, hi, hj, hrest⟩
  · obtain ⟨v, hv_i, hv_j⟩ := witnessIncidence_direction (K := K) (.inl i) (.inr j) (by simp)
    have hL := product_lifts_snd_ne_zero_of_one
      (fun k => witnessIncidence (.inl k) y) (fun k => witnessIncidence (.inl k) v)
      i hi hv_i hrest
    have hR := product_lifts_eq_zero
      (fun k => witnessIncidence (.inr k) y) (fun k => witnessIncidence (.inr k) v)
      j hj hv_j
    have he := congrArg (fun d : DualNumber K => d.snd) (h 0 v)
    simp only [incidencePencilEquation, incidenceProduct, witnessIncidence_dual] at he
    rw [hR, mul_zero, add_zero] at he
    simp [h8, smul_eq_mul, hs] at he
    exact hL (by simpa only [witnessIncidence_inl] using he)
  · obtain ⟨v, hv_j, hv_i⟩ := witnessIncidence_direction (K := K) (.inr j) (.inl i) (by simp)
    have hR := product_lifts_snd_ne_zero_of_one
      (fun k => witnessIncidence (.inr k) y) (fun k => witnessIncidence (.inr k) v)
      j hj hv_j hrest
    have hL := product_lifts_eq_zero
      (fun k => witnessIncidence (.inl k) y) (fun k => witnessIncidence (.inl k) v)
      i hi hv_i
    have he := congrArg (fun d : DualNumber K => d.snd) (h 0 v)
    simp only [incidencePencilEquation, incidenceProduct, witnessIncidence_dual] at he
    rw [hL, mul_zero, zero_add] at he
    simp [smul_eq_mul, sub_ne_zero.mpr hs1] at he
    exact hR he

end CharacteristicZero

end

end Mumford.Cubic
