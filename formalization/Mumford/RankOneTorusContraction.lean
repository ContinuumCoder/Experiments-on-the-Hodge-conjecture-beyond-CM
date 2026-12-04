import Mathlib
import Mumford.AdjointFactors

/-! # A root subgroup obtained by contracting a conjugate torus in SL₂(ℂ) -/

namespace Mumford.RankOneTorusContraction

open Matrix Filter Set Topology
open scoped MatrixGroups Matrix

noncomputable section

private abbrev SL₂ := SL(2, ℂ)
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

/-- Closedness in the entrywise complex topology, on matrix representatives. -/
def IsMatrixClosed (G : Subgroup SL₂) : Prop :=
  IsClosed ((fun g : SL₂ => g.val) '' (G : Set SL₂) : Set Mat₂)

/-- The determinant-one diagonal matrix with first entry z. -/
abbrev diagonalUnit (z : ℂˣ) : SL₂ := SpecialLinearGroup.diag2 z (Units.ne_zero z)

private abbrev torusParameter (c t : ℂ) := 1 + c * t ^ 2

private theorem val_inv (g : SL₂) : (g⁻¹).val = adjugate g.val := rfl

private theorem mul_apply_two (A B : Mat₂) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem matrixTwo_ext {A B : Mat₂} (h₀₀ : A 0 0 = B 0 0) (h₀₁ : A 0 1 = B 0 1)
    (h₁₀ : A 1 0 = B 1 0) (h₁₁ : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h₀₀
  · exact h₀₁
  · exact h₁₀
  · exact h₁₁

private def lowerCurve (g : SL₂) (c t : ℂ) : Mat₂ :=
  let A := g.val
  let s := torusParameter c t
  !![A 0 0 * A 1 1 * s - A 0 1 * A 1 0 * s⁻¹,
     A 0 0 * A 0 1 * t^2 * (s⁻¹ - s);
     A 1 0 * A 1 1 * c * (s + 1) * s⁻¹,
     A 0 0 * A 1 1 * s⁻¹ - A 0 1 * A 1 0 * s]

private theorem lowerCurve_continuousAt (g : SL₂) (c : ℂ) :
    ContinuousAt (lowerCurve g c) 0 := by
  apply continuousAt_pi.2
  intro i
  apply continuousAt_pi.2
  intro j
  have h : ContinuousAt (fun t : ℂ => torusParameter c t) 0 := by fun_prop
  have hi : ContinuousAt (fun t : ℂ => (torusParameter c t)⁻¹) 0 := h.inv₀ (by simp [torusParameter])
  fin_cases i <;> fin_cases j <;> simp [lowerCurve]
  all_goals fun_prop

private theorem lowerCurve_eq_conjugate (g : SL₂) (c t : ℂ) (ht : t ≠ 0) (hs : torusParameter c t ≠ 0) :
    lowerCurve g c t =
      (SpecialLinearGroup.diag2 t ht * g * SpecialLinearGroup.diag2 (torusParameter c t) hs * g⁻¹ *
        (SpecialLinearGroup.diag2 t ht)⁻¹ : SL₂).val := by
  change lowerCurve g c t =
    (SpecialLinearGroup.diag2 t ht).val * g.val * (SpecialLinearGroup.diag2 (torusParameter c t) hs).val *
      (g⁻¹).val * ((SpecialLinearGroup.diag2 t ht)⁻¹).val
  simp only [val_inv, SpecialLinearGroup.diag2_coe', adjugate_fin_two]
  apply matrixTwo_ext
  all_goals simp only [lowerCurve, mul_apply_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, mul_zero, zero_add, add_zero, neg_zero]
  all_goals dsimp only [torusParameter] at hs ⊢
  all_goals field_simp [ht, hs]
  all_goals ring

private theorem lowerCurve_zero (g : SL₂) (c : ℂ) :
    lowerCurve g c 0 =
      (SpecialLinearGroup.transvection (i := 1) (j := 0) (by decide)
        (g.val 1 0 * g.val 1 1 * c * 2) : SL₂).val := by
  have hd := g.det_coe
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [lowerCurve, torusParameter, hd, SpecialLinearGroup.transvection_coe]
  all_goals norm_num

/-- The contraction only uses the torus and its conjugate by the mixed
matrix. The conjugating matrix itself need not belong to the closed group. -/
theorem lowerRoot_mem_of_mixed_conjugate (G : Subgroup SL₂) (hclosed : IsMatrixClosed G)
    (htorus : ∀ z : ℂˣ, diagonalUnit z ∈ G) {g : SL₂}
    (hconj : ∀ z : ℂˣ, g * diagonalUnit z * g⁻¹ ∈ G)
    (hmix : g.val 1 0 * g.val 1 1 ≠ 0) (v : ℂ) :
    SpecialLinearGroup.transvection (i := 1) (j := 0) (by decide) v ∈ G := by
  let c := v / (g.val 1 0 * g.val 1 1 * 2)
  let B : Set Mat₂ := (fun g : SL₂ => g.val) '' (G : Set SL₂)
  have hcont := lowerCurve_continuousAt g c
  have hne : ∀ᶠ t in 𝓝 (0 : ℂ), torusParameter c t ≠ 0 := by
    have ht : ContinuousAt (fun t : ℂ => torusParameter c t) 0 := by fun_prop
    exact ht.eventually_ne (by simp [torusParameter])
  have ht0 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  have hm : ∀ᶠ t in 𝓝[≠] (0 : ℂ), lowerCurve g c t ∈ B := by
    filter_upwards [ht0, hne.filter_mono nhdsWithin_le_nhds] with t ht hs
    let a := SpecialLinearGroup.diag2 t ht
    let b := SpecialLinearGroup.diag2 (torusParameter c t) hs
    have ha : a ∈ G := htorus (Units.mk0 t ht)
    have hb : g * b * g⁻¹ ∈ G := hconj (Units.mk0 (torusParameter c t) hs)
    have hab : a * g * b * g⁻¹ * a⁻¹ ∈ G := by
      simpa only [mul_assoc] using G.mul_mem (G.mul_mem ha hb) (G.inv_mem ha)
    exact ⟨a * g * b * g⁻¹ * a⁻¹, hab,
      (lowerCurve_eq_conjugate g c t ht hs).symm⟩
  have hb : lowerCurve g c 0 ∈ B := hclosed.mem_of_tendsto hcont.continuousWithinAt hm
  have hv : g.val 1 0 * g.val 1 1 * c * 2 = v := by
    calc
      _ = c * (g.val 1 0 * g.val 1 1 * 2) := by ring
      _ = v := div_mul_cancel₀ v (mul_ne_zero hmix (by norm_num))
  rw [lowerCurve_zero, hv] at hb
  obtain ⟨a, ha, he⟩ := hb
  exact Subtype.val_injective he ▸ ha

/-- A mixed bottom row in the closed group is one way to supply a
conjugate torus. -/
theorem lowerRoot_mem_of_mixed_row (G : Subgroup SL₂) (hclosed : IsMatrixClosed G)
    (htorus : ∀ z : ℂˣ, diagonalUnit z ∈ G) {g : SL₂} (hg : g ∈ G)
    (hmix : g.val 1 0 * g.val 1 1 ≠ 0) (v : ℂ) :
    SpecialLinearGroup.transvection (i := 1) (j := 0) (by decide) v ∈ G :=
  lowerRoot_mem_of_mixed_conjugate G hclosed htorus
    (fun z => G.mul_mem (G.mul_mem hg (htorus z)) (G.inv_mem hg)) hmix v

private def swapLines : SL₂ := ⟨!![0, Complex.I; Complex.I, 0], by
  simp [Matrix.det_fin_two, Complex.I_mul_I]⟩

/-- Complex conjugation in a basis consisting of two conjugate Hodge
lines. The scalar `I` in the line-swap matrix keeps determinant one and
has no effect on conjugation. -/
def conjugateAndSwap : SL₂ →* SL₂ :=
  (MulAut.conj swapLines).toMonoidHom.comp (SpecialLinearGroup.map (starRingEnd ℂ))

private theorem conjugateAndSwap_val (g : SL₂) : (conjugateAndSwap g).val =
    !![star (g.val 1 1), star (g.val 1 0); star (g.val 0 1), star (g.val 0 0)] := by
  change swapLines.val * (starRingEnd ℂ).mapMatrix g.val * adjugate swapLines.val = _
  simp only [swapLines, adjugate_fin_two]
  have hI (a : ℂ) : Complex.I * a * -Complex.I = a := by
    rw [mul_comm Complex.I a, mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
  apply matrixTwo_ext
  all_goals simp only [mul_apply_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RingHom.mapMatrix_apply, zero_mul, mul_zero, zero_add, add_zero, neg_zero, hI]
  all_goals rfl

private def swapUnit (z : ℂˣ) : ℂˣ := (Units.map (starRingEnd ℂ).toMonoidHom z)⁻¹

private theorem swapUnit_involution (z : ℂˣ) : swapUnit (swapUnit z) = z := by
  apply Units.ext
  simp [swapUnit]

private theorem conjugateAndSwap_diagonal (z : ℂˣ) :
    conjugateAndSwap (diagonalUnit z) = diagonalUnit (swapUnit z) := by
  apply Subtype.ext
  simp only [conjugateAndSwap_val, SpecialLinearGroup.diag2_coe']
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [swapUnit, star_inv₀]

private theorem conjugateAndSwap_lower (v : ℂ) :
    conjugateAndSwap (SpecialLinearGroup.transvection (i := 1) (j := 0) (by decide) v) =
      SpecialLinearGroup.transvection (i := 0) (j := 1) (by decide) (star v) := by
  apply Subtype.ext
  simp only [conjugateAndSwap_val, SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- A mixed conjugate torus and stability under the actual conjugation
which exchanges the two lines generate all of `SL₂(ℂ)`. -/
theorem eq_top_of_mixed_conjugate (G : Subgroup SL₂) (hclosed : IsMatrixClosed G)
    (htorus : ∀ z : ℂˣ, diagonalUnit z ∈ G)
    (hflip : ∀ g ∈ G, conjugateAndSwap g ∈ G)
    {g : SL₂} (hconj : ∀ z : ℂˣ, g * diagonalUnit z * g⁻¹ ∈ G)
    (hmix : g.val 1 0 * g.val 1 1 ≠ 0 ∨ g.val 0 0 * g.val 0 1 ≠ 0) : G = ⊤ := by
  have hlow (v : ℂ) : SpecialLinearGroup.transvection (i := 1) (j := 0) (by decide) v ∈ G := by
    rcases hmix with hn | hn
    · exact lowerRoot_mem_of_mixed_conjugate G hclosed htorus hconj hn v
    · have hs : ∀ z : ℂˣ, conjugateAndSwap g * diagonalUnit z * (conjugateAndSwap g)⁻¹ ∈ G := by
        intro z
        simpa only [map_mul, map_inv, conjugateAndSwap_diagonal, swapUnit_involution] using
          hflip _ (hconj (swapUnit z))
      have hn' : (conjugateAndSwap g).val 1 0 * (conjugateAndSwap g).val 1 1 ≠ 0 := by
        rw [conjugateAndSwap_val]
        simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact mul_ne_zero (star_ne_zero.mpr (right_ne_zero_of_mul hn))
          (star_ne_zero.mpr (left_ne_zero_of_mul hn))
      exact lowerRoot_mem_of_mixed_conjugate G hclosed htorus hs hn' v
  have hupp (v : ℂ) : SpecialLinearGroup.transvection (i := 0) (j := 1) (by decide) v ∈ G := by
    simpa only [conjugateAndSwap_lower, star_star] using hflip _ (hlow (star v))
  apply top_unique
  intro a _
  apply Matrix.SL2.transvection_induction (fun a => a ∈ G) ?_ (fun _ _ => G.mul_mem) a
  intro i j hij v
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hupp v
  · exact hlow v
  · exact (hij rfl).elim

private theorem singleVal (i : Fin 3) (a : SL₂) (j : Fin 3) :
    ((Pi.mulSingle i a : Fin 3 → SL₂) j).val = if j = i then a.val else 1 := by
  by_cases h : j = i
  · subst j
    simp
  · rw [Pi.mulSingle_eq_of_ne h]
    simp [h]

private theorem supportedGroup_isMatrixClosed (G : Subgroup (Fin 3 → SL₂)) (i : Fin 3)
    (hclosed : IsClosed ((fun g : Fin 3 → SL₂ => fun j => (g j).val) '' (G : Set (Fin 3 → SL₂)))) :
    IsMatrixClosed (Mumford.AdjointFactors.supportedGroup G i) := by
  let v : (Fin 3 → SL₂) → (Fin 3 → Mat₂) := fun g j => (g j).val
  let u : Mat₂ → (Fin 3 → Mat₂) := fun A j => if j = i then A else 1
  have hu : Continuous u := continuous_pi fun j => by
    by_cases h : j = i
    · simp only [u, h, if_pos]
      exact continuous_id
    · simp only [u, h, if_neg]
      exact continuous_const
  have he : (fun a : SL₂ => a.val) '' (Mumford.AdjointFactors.supportedGroup G i : Set SL₂) =
      u ⁻¹' (v '' (G : Set (Fin 3 → SL₂))) := by
    ext A
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨Pi.mulSingle i a, ha, ?_⟩
      funext j
      exact singleVal i a j
    · rintro ⟨g, hg, hA⟩
      have hv (j : Fin 3) : (g j).val = u A j := congr_fun hA j
      have hi : (g i).val = A := by simpa [u] using hv i
      refine ⟨g i, ?_, hi⟩
      change Pi.mulSingle i (g i) ∈ G
      have hh : g = Pi.mulSingle i (g i) := by
        funext j
        apply Subtype.val_injective
        rw [hv, singleVal, hi]
      exact hh ▸ hg
  change IsClosed ((fun a : SL₂ => a.val) '' (Mumford.AdjointFactors.supportedGroup G i : Set SL₂))
  rw [he]
  exact hclosed.preimage hu

/-- In the full product group, contraction takes place entirely inside
the closed subgroup supported on the active factor. The active projection
itself is allowed to have non-closed image. -/
theorem supportedGroup_top_of_mixed_projection (G : Subgroup (Fin 3 → SL₂)) (i : Fin 3)
    (hclosed : IsClosed ((fun g : Fin 3 → SL₂ => fun j => (g j).val) '' (G : Set (Fin 3 → SL₂))))
    (htorus : ∀ z : ℂˣ, Pi.mulSingle i (diagonalUnit z) ∈ G)
    (hflip : ∀ a : SL₂, Pi.mulSingle i a ∈ G → Pi.mulSingle i (conjugateAndSwap a) ∈ G)
    (hmix : ∃ g ∈ G, (g i).val 1 0 * (g i).val 1 1 ≠ 0 ∨ (g i).val 0 0 * (g i).val 0 1 ≠ 0) :
    Mumford.AdjointFactors.supportedGroup G i = ⊤ := by
  obtain ⟨g, hg, hm⟩ := hmix
  apply eq_top_of_mixed_conjugate _ (supportedGroup_isMatrixClosed G i hclosed) htorus hflip
    (g := g i) ?_ hm
  intro z
  change Pi.mulSingle i (g i * diagonalUnit z * (g i)⁻¹) ∈ G
  have hc : Pi.mulSingle i (g i * diagonalUnit z * (g i)⁻¹) =
      g * Pi.mulSingle i (diagonalUnit z) * g⁻¹ := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.mulSingle_eq_of_ne h]
  rw [hc]
  exact G.mul_mem (G.mul_mem hg (htorus z)) (G.inv_mem hg)

#print axioms lowerRoot_mem_of_mixed_row
#print axioms lowerRoot_mem_of_mixed_conjugate
#print axioms eq_top_of_mixed_conjugate
#print axioms supportedGroup_top_of_mixed_projection

end

end Mumford.RankOneTorusContraction
