import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The normal coefficient of the simple-pole to double-pole
differential in coordinates logarithmic along the other boundary
components. Each four-wedge is oriented against its omitted direction. -/

namespace Mumford.Cubic.Toric

noncomputable section
set_option maxHeartbeats 4700000

variable {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι] [DecidableEq ι]

def normalPoleDifferential (g : A) (D : ι → Derivation K A A) (u : ι → A) : A :=
  ∑ j, (g * D j (u j) - D j g * u j)

/-- Changing a local equation by a unit rescales a simple-pole numerator
by that unit and the resulting double-pole numerator by its square. The
identity already holds before requiring the scale to be invertible. -/
theorem normalPoleDifferential_rescale (v g : A) (D : ι → Derivation K A A) (u : ι → A) :
    normalPoleDifferential (v * g) D (fun j => v * u j) =
      v ^ 2 * normalPoleDifferential g D u := by
  unfold normalPoleDifferential
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (v * g) * D j (v * u j) - D j (v * g) * (v * u j) =
    v ^ 2 * (g * D j (u j) - D j g * u j)
  rw [(D j).leibniz, (D j).leibniz]
  simp only [smul_eq_mul]
  ring

/-- In the pole differential, all tangential derivatives disappear
on the strict transform and the normal derivative is minus the
omitted-normal coefficient. -/
theorem normalPoleDifferential_residue (g : A) (D : ι → Derivation K A A) (i : ι)
    (hD : ∀ j, D j g = if j = i then 1 else 0) (u : ι → A) :
    Ideal.Quotient.mk (Ideal.span {g}) (normalPoleDifferential g D u) =
      -Ideal.Quotient.mk (Ideal.span {g}) (u i) := by
  let q := Ideal.Quotient.mk (Ideal.span ({g} : Set A))
  have hq : q g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))
  change q (∑ j, (g * D j (u j) - D j g * u j)) = _
  rw [map_sum]
  simp only [map_sub,map_mul,hq,zero_mul,zero_sub]
  rw [Finset.sum_eq_single i]
  · simp [hD,q]
  · intro j _ hj
    simp [hD,hj]
  · simp

theorem normalPoleDifferential_mem_strictIdeal (g : A) (D : ι → Derivation K A A) (i : ι)
    (hD : ∀ j, D j g = if j = i then 1 else 0) (u : ι → A) :
    normalPoleDifferential g D u ∈ Ideal.span {g} ↔ u i ∈ Ideal.span {g} := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,normalPoleDifferential_residue g D i hD,
    neg_eq_zero,Ideal.Quotient.eq_zero_iff_mem]

theorem normalPoleDifferential_top_lift (g : A) (D : ι → Derivation K A A) (i : ι)
    (hD : ∀ j, D j g = if j = i then 1 else 0) (y : A) :
    ∃ u : ι → A, y - normalPoleDifferential g D u ∈ Ideal.span {g} := by
  refine ⟨Pi.single i (-y),?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,normalPoleDifferential_residue g D i hD,Pi.single_eq_same]
  simp

/-- The inclusion of the two logarithmic terms into the terms with
one and two allowed poles induces the expected equality of kernels
and quotient representatives. -/
theorem normalPoleDifferential_twoTerm (g : A) (D : ι → Derivation K A A) (i : ι)
    (hD : ∀ j, D j g = if j = i then 1 else 0) :
    (∀ u : ι → A, normalPoleDifferential g D u = 0 → u i ∈ Ideal.span {g}) ∧
      (∀ v : A, ∃ u : ι → A, v - normalPoleDifferential g D u ∈ Ideal.span {g}) ∧
      (∀ v ∈ Ideal.span ({g} : Set A), (∃ u : ι → A, normalPoleDifferential g D u = v) →
        ∃ u : ι → A, u i ∈ Ideal.span {g} ∧ normalPoleDifferential g D u = v) := by
  refine ⟨fun u hu => (normalPoleDifferential_mem_strictIdeal g D i hD u).mp (hu.symm ▸ (Ideal.span {g}).zero_mem),
    normalPoleDifferential_top_lift g D i hD,?_⟩
  rintro v hv ⟨u,hu⟩
  exact ⟨u,(normalPoleDifferential_mem_strictIdeal g D i hD u).mp (hu.symm ▸ hv),hu⟩

/-- In a normal coordinate, the omitted-normal coefficient of a
logarithmic four-form is divisible by the local equation. Dividing the
output of the pole differential by that equation leaves the tangential
derivatives and one term that is zero on the strict transform. -/
theorem logarithmicDifferential_normalCoordinate (g : A) (D : ι → Derivation K A A) (i : ι)
    (hD : ∀ j, D j g = if j = i then 1 else 0) (u : ι → A) (v : A) :
    normalPoleDifferential g D (Function.update u i (g * v)) =
      g * ((∑ j ∈ Finset.univ.erase i, D j (u j)) + g * D i v) := by
  unfold normalPoleDifferential
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), mul_add, Finset.mul_sum]
  have ht : (∑ j ∈ Finset.univ.erase i,
      (g * D j (Function.update u i (g * v) j) - D j g * Function.update u i (g * v) j)) =
      ∑ j ∈ Finset.univ.erase i, g * D j (u j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp [hD, hji]
  rw [ht]
  apply congrArg (fun z : A => (∑ j ∈ Finset.univ.erase i, g * D j (u j)) + z)
  rw [Function.update_self, hD i, if_pos rfl, (D i).leibniz]
  rw [hD i, if_pos rfl]
  simp only [smul_eq_mul, one_mul]
  ring

/-- The local logarithmic residue intertwines the differentials in the
two-term complexes, in the frame oriented by the normal coordinate. -/
theorem logarithmicDifferential_residue (g : A) (D : ι → Derivation K A A) (i : ι)
    (hD : ∀ j, D j g = if j = i then 1 else 0) (u : ι → A) (v : A) :
    ∃ b : A,
      normalPoleDifferential g D (Function.update u i (g * v)) = g * b ∧
        Ideal.Quotient.mk (Ideal.span {g}) b =
          ∑ j ∈ Finset.univ.erase i, Ideal.Quotient.mk (Ideal.span {g}) (D j (u j)) := by
  let q := Ideal.Quotient.mk (Ideal.span ({g} : Set A))
  have hg : q g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))
  refine ⟨(∑ j ∈ Finset.univ.erase i, D j (u j)) + g * D i v,
    logarithmicDifferential_normalCoordinate g D i hD u v, ?_⟩
  change q _ = _
  simp only [map_add, map_mul, hg, zero_mul, add_zero, map_sum]
  rfl

/-- In the local logarithmic frame, zero residue is equivalent to
having a regular numerator after cancelling the strict-transform equation. -/
theorem logarithmicFourForm_residue_eq_zero_iff (g : A) (i : ι) (u : ι → A) (v : A) :
    (∀ j ≠ i, Ideal.Quotient.mk (Ideal.span {g}) (u j) = 0) ↔
      ∃ w : ι → A, Function.update u i (g * v) = fun j => g * w j := by
  constructor
  · intro h
    have hg (j : ι) : ∃ c : A, Function.update u i (g * v) j = g * c := by
      by_cases hj : j = i
      · exact ⟨v, by simp [hj]⟩
      · obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (h j hj))
        exact ⟨c, by simpa only [Function.update_of_ne hj] using hc⟩
    choose w hw using hg
    exact ⟨w, funext hw⟩
  · rintro ⟨w,hw⟩ j hj
    have he := congrFun hw j
    rw [Function.update_of_ne hj] at he
    rw [he, map_mul]
    have hz : Ideal.Quotient.mk (Ideal.span ({g} : Set A)) g = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))
    rw [hz, zero_mul]

/-- In the same local frame the residue realizes every form on the
strict-transform coordinate quotient. -/
theorem logarithmicFourForm_residue_surjective (g : A) (i : ι)
    (α : {j : ι // j ≠ i} → A ⧸ Ideal.span ({g} : Set A)) :
    ∃ u : ι → A, ∀ j : {j : ι // j ≠ i}, Ideal.Quotient.mk (Ideal.span {g}) (u j) = α j := by
  choose w hw using fun j => Ideal.Quotient.mk_surjective (α j)
  refine ⟨fun j => if h : j ≠ i then w ⟨j,h⟩ else 0, ?_⟩
  intro j
  simpa only [dif_pos j.property] using hw j

#print axioms normalPoleDifferential_residue
#print axioms normalPoleDifferential_twoTerm
#print axioms normalPoleDifferential_rescale
#print axioms logarithmicDifferential_residue
#print axioms logarithmicFourForm_residue_eq_zero_iff
#print axioms logarithmicFourForm_residue_surjective

end
end Mumford.Cubic.Toric
