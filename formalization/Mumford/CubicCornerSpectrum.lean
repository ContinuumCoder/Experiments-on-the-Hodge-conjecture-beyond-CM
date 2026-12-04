import Mumford.Cubic

/-!
# Newton face calculation for the three-variable corner

The corner is `pqr + p⁴ + q⁴ + r⁴`. The calculation uses the compact
face expression (5) of Jung, Kim, Saito and Yoon, *Spectrum of
non-degenerate functions with simplicial Newton polytopes*,
arXiv:1911.09465v5. All exponents are expressed in quarters. The final
theorem computes the combinatorial expression of that formula.
-/

namespace Mumford.Cubic.CornerSpectrum

private abbrev Mask := Fin 16
private abbrev Vertex := Fin 4
private abbrev Axis := Fin 3

private def inFace (s : Mask) (i : Vertex) : Bool := s.val.testBit i.val

private def onAxis (i : Axis) : Vertex := i.castSucc

private def missesAxis (s : Mask) : Prop := ∃ j : Axis, inFace s (onAxis j) = false

private instance (s : Mask) : Decidable (missesAxis s) := inferInstanceAs (Decidable (∃ j : Axis, _))

private def dimCone (s : Mask) : ℕ := (Finset.univ.filter fun i : Vertex => inFace s i).card

private def coordinateCount (s : Mask) : ℕ := if inFace s 3 then 3 else dimCone s

private def exponentVector (i : Vertex) (j : Axis) : ℕ :=
  if i = 3 then 1 else if i = onAxis j then 4 else 0

private def weight (w : Axis → ℚ) (i : Vertex) : ℚ :=
  (exponentVector i 0 : ℚ) * w 0 + (exponentVector i 1 : ℚ) * w 1 + (exponentVector i 2 : ℚ) * w 2

private theorem weight_onAxis (w : Axis → ℚ) (j : Axis) : weight w (onAxis j) = 4 * w j := by
  fin_cases j <;> norm_num [weight, exponentVector, onAxis, Fin.castSucc]

private theorem weight_center (w : Axis → ℚ) : weight w 3 = w 0 + w 1 + w 2 := by simp [weight, exponentVector]

private def exposingLevel (s : Mask) : ℕ := if inFace s 3 then 4 * (4 - dimCone s) else 4

private def exposingNatWeight (s : Mask) (j : Axis) : ℕ :=
  if inFace s 3 then
    if inFace s (onAxis j) then 4 - dimCone s else 5 - dimCone s
  else if inFace s (onAxis j) then 1 else 3

private def natWeight (w : Axis → ℕ) (i : Vertex) : ℕ :=
  exponentVector i 0 * w 0 + exponentVector i 1 * w 1 + exponentVector i 2 * w 2

private theorem weight_natCast (w : Axis → ℕ) (i : Vertex) :
    weight (fun j => (w j : ℚ)) i = (natWeight w i : ℚ) := by
  simp [weight, natWeight]

set_option maxHeartbeats 1200000 in
private theorem exposingWeight_certificate : ∀ s : Mask, s ≠ 0 → missesAxis s →
    (∀ j : Axis, 0 < exposingNatWeight s j) ∧
      (∀ i : Vertex, exposingLevel s ≤ natWeight (exposingNatWeight s) i ∧
        (natWeight (exposingNatWeight s) i = exposingLevel s ↔ inFace s i = true)) := by decide

/-- The nonempty compact faces are exposed by strictly positive weights.
Among nonempty vertex subsets, exactly those missing an axis vertex occur. -/
theorem compactCornerFaces (s : Mask) (hs : s ≠ 0) : missesAxis s ↔
    ∃ (w : Axis → ℚ) (c : ℚ), (∀ j, 0 < w j) ∧
      ∀ i, c ≤ weight w i ∧ (weight w i = c ↔ inFace s i = true) := by
  constructor
  · intro hm
    obtain ⟨hpos, h⟩ := exposingWeight_certificate s hs hm
    refine ⟨fun j => (exposingNatWeight s j : ℚ), (exposingLevel s : ℚ), ?_, ?_⟩
    · intro j
      change (0 : ℚ) < (exposingNatWeight s j : ℚ)
      exact_mod_cast hpos j
    · intro i
      rw [weight_natCast]
      exact ⟨by exact_mod_cast (h i).1, by exact_mod_cast (h i).2⟩
  · rintro ⟨w, c, hw, h⟩
    by_contra! hm
    have ha (j : Axis) : 4 * w j = c := by
      rw [← weight_onAxis]
      have hj : inFace s (onAxis j) = true := by
        cases hvalue : inFace s (onAxis j)
        · exact (hm ⟨j, hvalue⟩).elim
        · rfl
      exact (h (onAxis j)).2.mpr hj
    have hl := (h 3).1
    rw [weight_center] at hl
    have hp := hw 0
    linarith [ha 0, ha 1, ha 2]

private def openFaceWeightCoordinates (s : Mask) (a : Vertex → ℚ) (j : Axis) : ℚ :=
  ∑ i : Vertex, if inFace s i then (exponentVector i j : ℚ) * a i else 0

private theorem openFaceWeightCoordinates_center (s : Mask) (a : Vertex → ℚ) (j : Axis)
    (hc : inFace s 3 = true) (hj : inFace s (onAxis j) = false) :
    openFaceWeightCoordinates s a j = a 3 := by
  unfold openFaceWeightCoordinates
  rw [Finset.sum_eq_single (3 : Vertex)]
  · simp [hc, exponentVector]
  · intro i _ hi
    by_cases h : i = onAxis j
    · simp [h, hj]
    · simp [exponentVector, hi, h]
  · simp

private theorem noOpenLatticePoint_containingCenter (s : Mask) (hc : inFace s 3 = true) (hm : missesAxis s)
    (a : Vertex → ℚ) (ha : ∀ i, inFace s i = true → 0 < a i ∧ a i < 1) (m : Axis → ℕ) :
    ¬ ∀ j, openFaceWeightCoordinates s a j = m j := by
  intro h
  obtain ⟨j, hj⟩ := hm
  have hq := h j
  rw [openFaceWeightCoordinates_center s a j hc hj] at hq
  obtain ⟨h₀, h₁⟩ := ha 3 hc
  rw [hq] at h₀ h₁
  have hn₀ : 0 < m j := by exact_mod_cast h₀
  have hn₁ : m j < 1 := by exact_mod_cast h₁
  omega

private theorem openFaceWeightCoordinates_axes (s : Mask) (a : Vertex → ℚ) (j : Axis)
    (hc : inFace s 3 = false) :
    openFaceWeightCoordinates s a j = if inFace s (onAxis j) then 4 * a (onAxis j) else 0 := by
  unfold openFaceWeightCoordinates
  rw [Finset.sum_eq_single (onAxis j)]
  · have hne : onAxis j ≠ (3 : Vertex) := Fin.castSucc_ne_last j
    have he : exponentVector (onAxis j) j = 4 := by simp [exponentVector, hne]
    rw [he]
    rfl
  · intro i _ hi
    by_cases h : i = 3
    · simp [h, hc]
    · simp [exponentVector, h, hi]
  · simp

private def axisLatticePoint (s : Mask) (m : Axis → ℕ) : Prop :=
  ∀ j, if inFace s (onAxis j) then 0 < m j ∧ m j < 4 else m j = 0

private instance (s : Mask) (m : Axis → ℕ) : Decidable (axisLatticePoint s m) := inferInstanceAs (Decidable (∀ _j : Axis, _))

private theorem openLatticePoint_axes_iff (s : Mask) (hc : inFace s 3 = false) (m : Axis → ℕ) :
    (∃ a : Vertex → ℚ, (∀ i, inFace s i = true → 0 < a i ∧ a i < 1) ∧
      ∀ j, openFaceWeightCoordinates s a j = m j) ↔ axisLatticePoint s m := by
  constructor
  · rintro ⟨a, ha, hm⟩ j
    have h := hm j
    rw [openFaceWeightCoordinates_axes s a j hc] at h
    split <;> rename_i hj
    · rw [ite_eq_left hj] at h
      have h0 := (ha (onAxis j) hj).1
      have h1 := (ha (onAxis j) hj).2
      constructor
      · exact_mod_cast (show (0 : ℚ) < m j by linarith)
      · exact_mod_cast (show (m j : ℚ) < 4 by linarith)
    · rw [ite_eq_right hj] at h
      exact_mod_cast h.symm
  · intro hm
    let a (i : Vertex) : ℚ := Fin.lastCases 0 (fun j : Axis => (m j : ℚ) / 4) i
    have ha (j : Axis) : a (onAxis j) = (m j : ℚ) / 4 := by simp [a, onAxis]
    refine ⟨a, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hc]
      · intro hi
        have hj : inFace s (onAxis j) = true := hi
        have h := hm j
        rw [ite_eq_left hj] at h
        change 0 < a (onAxis j) ∧ a (onAxis j) < 1
        rw [ha]
        exact ⟨div_pos (by exact_mod_cast h.1) (by norm_num),
          by linarith [(show (m j : ℚ) < 4 by exact_mod_cast h.2)]⟩
    · intro j
      rw [openFaceWeightCoordinates_axes s a j hc]
      have h := hm j
      by_cases hj : inFace s (onAxis j) = true
      · rw [ite_eq_left hj, ha]
        ring
      · rw [ite_eq_right hj]
        rw [ite_eq_right hj] at h
        simp [h]

private def allFaces : Finset Mask := Finset.univ.filter missesAxis

private def included (s t : Mask) : Bool := (List.finRange 4).all fun i => !(inFace s i) || inFace t i

-- Coefficients of the incidence polynomial r_s(t), with ordinary exponents.
private def incidenceCoeff (s : Mask) (n : ℕ) : ℤ :=
  ∑ t ∈ allFaces, if included s t then
    let k := coordinateCount t
    let d := dimCone t
    (-1 : ℤ) ^ (3 - k) * ((Nat.choose (k - d) n : ℕ) : ℤ) * (-1 : ℤ) ^ (k - d - n)
    else 0

private theorem incidenceDegreeBound : ∀ t : Mask, coordinateCount t - dimCone t ≤ 2 := by decide

theorem incidenceCoeff_eq_zero_of_large (s : Mask) {n : ℕ} (hn : 2 < n) : incidenceCoeff s n = 0 := by
  unfold incidenceCoeff
  apply Finset.sum_eq_zero
  intro t _
  split
  · have h : coordinateCount t - dimCone t < n := (incidenceDegreeBound t).trans_lt hn
    simp [Nat.choose_eq_zero_of_lt h]
  · rfl

private def latticeWeightCoeff (s : Mask) (n : ℕ) : ℤ :=
  if inFace s 3 then 0 else
    ((Finset.univ.filter (fun m : Axis → Fin 4 => axisLatticePoint s (fun j => (m j).val) ∧
      (∑ j : Axis, (m j).val) = n)).card : ℤ)

private theorem latticeWeightCoeff_eq_zero_of_large (s : Mask) {n : ℕ} (hn : 9 < n) : latticeWeightCoeff s n = 0 := by
  unfold latticeWeightCoeff
  split
  · rfl
  · have hsum (m : Axis → Fin 4) : (∑ j : Axis, (m j).val) ≤ 9 := by
      calc
        _ ≤ ∑ _j : Axis, 3 := Finset.sum_le_sum (fun j _ => Nat.le_of_lt_succ (m j).isLt)
        _ = 9 := by simp
    have hne (m : Axis → Fin 4) : (∑ j : Axis, (m j).val) ≠ n := fun e => hn.not_ge (e ▸ hsum m)
    simp [hne]

private def axisSpectralTerm (s : Mask) (q : ℕ) : ℤ :=
  ∑ i : Fin 3, if 4 * i.val ≤ q then incidenceCoeff s i.val * latticeWeightCoeff s (q - 4 * i.val) else 0

/-- The compact face expression for the corner with quarter exponents. -/
def cornerCoefficient (q : ℕ) : ℤ := ∑ s ∈ allFaces, axisSpectralTerm s q

private theorem cornerCoefficient_eq_zero_of_large {q : ℕ} (hq : 17 < q) : cornerCoefficient q = 0 := by
  unfold cornerCoefficient axisSpectralTerm
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro i _
  have hi : i.val < 3 := i.isLt
  have h : 9 < q - 4 * i.val := by omega
  simp [latticeWeightCoeff_eq_zero_of_large s h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem cornerCoefficient_eq_finite (q : Fin 18) :
    cornerCoefficient q.val = ((cornerSpectrum.count q.val : ℕ) : ℤ) := by
  revert q
  decide

/-- The compact-face formula has the corner multiplicities cited in the manuscript. -/
theorem cornerCoefficient_eq (q : ℕ) : cornerCoefficient q = ((cornerSpectrum.count q : ℕ) : ℤ) := by
  by_cases h : q < 18
  · exact cornerCoefficient_eq_finite ⟨q, h⟩
  · rw [cornerCoefficient_eq_zero_of_large (by omega)]
    have hm : ∀ j ∈ cornerSpectrum, j ≤ 8 := by decide
    simp [List.count_eq_zero.mpr (show q ∉ cornerSpectrum from fun hq => (hm q hq).not_gt (by omega))]

#print axioms compactCornerFaces
#print axioms cornerCoefficient_eq

end Mumford.Cubic.CornerSpectrum
