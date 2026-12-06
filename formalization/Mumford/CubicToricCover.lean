import Mumford.CubicToricCone

/-! The displayed smooth cones cover the positive orthant. The proof
starts with the six Newton minimum regions and follows their explicit
triangulations and star subdivisions. -/

namespace Mumford.Cubic.Toric

noncomputable section
set_option maxHeartbeats 4800000

private def vertexValue (w : WeightVector) (v : Fin 6) : ℝ :=
  ∑ i, w i * (vertexExponent v i : ℝ)

private theorem vertexValue_formula (w : WeightVector) : vertexValue w =
    ![2*w 0,w 1+w 2+w 3,4*w 4,4*w 1,4*w 2,4*w 3] := by
  funext i
  fin_cases i <;> simp [vertexValue,vertexExponent,Fin.sum_univ_succ,add_assoc] <;> ring

private def baseRows (B : Fin 5 → Fin 11) : Fin 5 → WeightVector := realRay ∘ B

private def cubicBase : Fin 5 → Fin 11 := ![0,4,5,6,7]

private def cubicMiddle : Fin 5 → Fin 11 := ![8,4,5,6,7]

private def sectorBase (v : Fin 11) (j : Fin 3) : Fin 5 → Fin 11 :=
  (![![v,5,1,2,3],![v,5,6,2,3],![v,5,6,7,3]] : Fin 3 → Fin 5 → Fin 11) j

private def quarticBase (a : Fin 3) (late : Bool) : Fin 5 → Fin 11 :=
  if late then (![![0,4,6,7,3],![0,4,5,7,3],![0,4,5,6,2]] : Fin 3 → Fin 5 → Fin 11) a
  else (![![0,4,6,2,3],![0,4,5,1,3],![0,4,5,1,2]] : Fin 3 → Fin 5 → Fin 11) a

private theorem rows_update (B : Fin 5 → Fin 11) (i : Fin 5) (p : Fin 11) :
    baseRows (Function.update B i p) = Function.update (baseRows B) i (realRay p) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [baseRows]
  · simp [baseRows,Function.update_of_ne hj]

private theorem cubic_minimum_mem_base (w : WeightVector)
    (h : ∀ v, vertexValue w 1 ≤ vertexValue w v) : w ∈ positiveSpan (baseRows cubicBase) := by
  simp only [vertexValue_formula] at h
  let m := w 1+w 2+w 3
  have hz : m ≤ 2*w 0 := h 0
  have ht : m ≤ 4*w 4 := h 2
  have hp : m ≤ 4*w 1 := h 3
  have hq : m ≤ 4*w 2 := h 4
  have hr : m ≤ 4*w 3 := h 5
  refine ⟨![w 0-m/2,w 4-m/4,w 1-m/4,w 2-m/4,w 3-m/4],?_,?_⟩
  · intro i
    fin_cases i <;> simp <;> linarith
  · funext i
    fin_cases i <;> simp [linearCombination,baseRows,cubicBase,realRay,ray,Fin.sum_univ_succ,m] <;> ring

private theorem sector_mem (v : Fin 11) (a p q r b : ℝ)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hSum : a ≤ p+q+r) :
    ∃ j : Fin 3, (fun i => (![2*a,a+p,a+q,a+r,a] : WeightVector) i + b*realRay v i) ∈
      positiveSpan (baseRows (sectorBase v j)) := by
  by_cases h1 : a ≤ p
  · refine ⟨0,![b,a,p-a,q,r],?_,?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith
    · funext i
      fin_cases i <;> simp [linearCombination,baseRows,sectorBase,realRay,ray,Fin.sum_univ_succ] <;> ring
  by_cases h2 : a ≤ p+q
  · refine ⟨1,![b,p,a-p,p+q-a,r],?_,?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith
    · funext i
      fin_cases i <;> simp [linearCombination,baseRows,sectorBase,realRay,ray,Fin.sum_univ_succ] <;> ring
  · refine ⟨2,![b,p,q,a-p-q,p+q+r-a],?_,?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith
    · funext i
      fin_cases i <;> simp [linearCombination,baseRows,sectorBase,realRay,ray,Fin.sum_univ_succ] <;> ring

private theorem square_minimum_mem_sector (w : WeightVector) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ v, vertexValue w 0 ≤ vertexValue w v) : ∃ j : Fin 3, w ∈ positiveSpan (baseRows (sectorBase 4 j)) := by
  simp only [vertexValue_formula] at h
  let a := w 0 / 2
  have hC : 2*w 0 ≤ w 1+w 2+w 3 := h 1
  have hT : 2*w 0 ≤ 4*w 4 := h 2
  have hP : 2*w 0 ≤ 4*w 1 := h 3
  have hQ : 2*w 0 ≤ 4*w 2 := h 4
  have hR : 2*w 0 ≤ 4*w 3 := h 5
  have ha : 0 ≤ a := by dsimp [a]; linarith [hw 0]
  obtain ⟨j,hj⟩ := sector_mem 4 a (w 1-a) (w 2-a) (w 3-a) (w 4-a) ha
    (by dsimp [a]; linarith) (by dsimp [a]; linarith) (by dsimp [a]; linarith) (by dsimp [a]; linarith)
    (by dsimp [a]; linarith)
  refine ⟨j,?_⟩
  have hEval : (fun i => (![2*a,a+(w 1-a),a+(w 2-a),a+(w 3-a),a] : WeightVector) i + (w 4-a)*realRay 4 i) = w := by
    funext i
    fin_cases i <;> simp [realRay,ray,a] <;> ring
  rwa [hEval] at hj

private theorem radial_minimum_mem_sector (w : WeightVector) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ v, vertexValue w 2 ≤ vertexValue w v) : ∃ j : Fin 3, w ∈ positiveSpan (baseRows (sectorBase 0 j)) := by
  simp only [vertexValue_formula] at h
  let a := w 4
  have hC : 4*w 4 ≤ w 1+w 2+w 3 := h 1
  have hZ : 4*w 4 ≤ 2*w 0 := h 0
  have hP : 4*w 4 ≤ 4*w 1 := h 3
  have hQ : 4*w 4 ≤ 4*w 2 := h 4
  have hR : 4*w 4 ≤ 4*w 3 := h 5
  obtain ⟨j,hj⟩ := sector_mem 0 a (w 1-a) (w 2-a) (w 3-a) (w 0-2*a) (hw 4)
    (by dsimp [a]; linarith) (by dsimp [a]; linarith) (by dsimp [a]; linarith) (by dsimp [a]; linarith)
    (by dsimp [a]; linarith)
  refine ⟨j,?_⟩
  have hEval : (fun i => (![2*a,a+(w 1-a),a+(w 2-a),a+(w 3-a),a] : WeightVector) i + (w 0-2*a)*realRay 0 i) = w := by
    funext i
    fin_cases i <;> simp [realRay,ray,a] <;> ring
  rwa [hEval] at hj

private theorem quartic_mem (a : Fin 3) (s q r h k : ℝ) (hs : 0 ≤ s) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hSum : s ≤ q+r) :
    ∃ late : Bool, ((![![2*s+h,s,s+q,s+r,s+k],![2*s+h,s+q,s,s+r,s+k],![2*s+h,s+q,s+r,s,s+k]] :
      Fin 3 → WeightVector) a) ∈ positiveSpan (baseRows (quarticBase a late)) := by
  by_cases hA : s ≤ q
  · refine ⟨false,![h,k,s,q-s,r],?_,?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith
    · funext i
      fin_cases a <;> fin_cases i <;> simp [linearCombination,baseRows,quarticBase,realRay,ray,Fin.sum_univ_succ] <;> ring
  · refine ⟨true,![h,k,q,s-q,q+r-s],?_,?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith
    · funext i
      fin_cases a <;> fin_cases i <;> simp [linearCombination,baseRows,quarticBase,realRay,ray,Fin.sum_univ_succ] <;> ring

private theorem quartic_minimum_mem_base (w : WeightVector) (hw : ∀ i, 0 ≤ w i) (a : Fin 3)
    (h : ∀ v, vertexValue w (⟨a.val+3,by omega⟩ : Fin 6) ≤ vertexValue w v) :
    ∃ late : Bool, w ∈ positiveSpan (baseRows (quarticBase a late)) := by
  simp only [vertexValue_formula] at h
  fin_cases a
  · have hP : ∀ v, 4*w 1 ≤ (![2*w 0,w 1+w 2+w 3,4*w 4,4*w 1,4*w 2,4*w 3] : Fin 6→ℝ) v := h
    have h2 : 4*w 1 ≤ 4*w 2 := hP 4
    have h3 : 4*w 1 ≤ 4*w 3 := hP 5
    have h0 : 4*w 1 ≤ 2*w 0 := hP 0
    have h4 : 4*w 1 ≤ 4*w 4 := hP 2
    have hC : 4*w 1 ≤ w 1+w 2+w 3 := hP 1
    obtain ⟨b,hb⟩ := quartic_mem 0 (w 1) (w 2-w 1) (w 3-w 1) (w 0-2*w 1) (w 4-w 1) (hw 1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hv : (![2*w 1+(w 0-2*w 1),w 1,w 1+(w 2-w 1),w 1+(w 3-w 1),w 1+(w 4-w 1)] : WeightVector) = w := by
      funext i
      fin_cases i <;> simp
    change (![2*w 1+(w 0-2*w 1),w 1,w 1+(w 2-w 1),w 1+(w 3-w 1),w 1+(w 4-w 1)] : WeightVector) ∈ _ at hb
    exact ⟨b,hv ▸ hb⟩
  · have hQ : ∀ v, 4*w 2 ≤ (![2*w 0,w 1+w 2+w 3,4*w 4,4*w 1,4*w 2,4*w 3] : Fin 6→ℝ) v := h
    have h1 : 4*w 2 ≤ 4*w 1 := hQ 3
    have h3 : 4*w 2 ≤ 4*w 3 := hQ 5
    have h0 : 4*w 2 ≤ 2*w 0 := hQ 0
    have h4 : 4*w 2 ≤ 4*w 4 := hQ 2
    have hC : 4*w 2 ≤ w 1+w 2+w 3 := hQ 1
    obtain ⟨b,hb⟩ := quartic_mem 1 (w 2) (w 1-w 2) (w 3-w 2) (w 0-2*w 2) (w 4-w 2) (hw 2)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hv : (![2*w 2+(w 0-2*w 2),w 2+(w 1-w 2),w 2,w 2+(w 3-w 2),w 2+(w 4-w 2)] : WeightVector) = w := by
      funext i
      fin_cases i <;> simp
    change (![2*w 2+(w 0-2*w 2),w 2+(w 1-w 2),w 2,w 2+(w 3-w 2),w 2+(w 4-w 2)] : WeightVector) ∈ _ at hb
    exact ⟨b,hv ▸ hb⟩
  · have hR : ∀ v, 4*w 3 ≤ (![2*w 0,w 1+w 2+w 3,4*w 4,4*w 1,4*w 2,4*w 3] : Fin 6→ℝ) v := h
    have h1 : 4*w 3 ≤ 4*w 1 := hR 3
    have h2 : 4*w 3 ≤ 4*w 2 := hR 4
    have h0 : 4*w 3 ≤ 2*w 0 := hR 0
    have h4 : 4*w 3 ≤ 4*w 4 := hR 2
    have hC : 4*w 3 ≤ w 1+w 2+w 3 := hR 1
    obtain ⟨b,hb⟩ := quartic_mem 2 (w 3) (w 1-w 3) (w 2-w 3) (w 0-2*w 3) (w 4-w 3) (hw 3)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hv : (![2*w 3+(w 0-2*w 3),w 3+(w 1-w 3),w 3+(w 2-w 3),w 3,w 3+(w 4-w 3)] : WeightVector) = w := by
      funext i
      fin_cases i <;> simp
    change (![2*w 3+(w 0-2*w 3),w 3+(w 1-w 3),w 3+(w 2-w 3),w 3,w 3+(w 4-w 3)] : WeightVector) ∈ _ at hb
    exact ⟨b,hv ▸ hb⟩

private def cubicStarCoef : WeightVector := ![1/2,1/4,1/4,1/4,1/4]

private def cubicSecondCoef : WeightVector := ![0,1/2,1/2,1/2,1/2]

private def squareStarRay (j : Fin 3) : Fin 11 := if j = 2 then 9 else 10

private def squareStarCoef (j : Fin 3) : WeightVector :=
  if j = 2 then ![1/2,1/2,1/2,1/2,0] else ![1/2,1/2,0,1/2,1/2]

private theorem cubicStarCoord :
    linearCombination (baseRows cubicBase) cubicStarCoef = realRay 8 := by
  funext j
  fin_cases j <;> norm_num [linearCombination,baseRows,cubicBase,cubicStarCoef,realRay,ray,Fin.sum_univ_succ]

private theorem cubicSecondCoord :
    linearCombination (baseRows cubicMiddle) cubicSecondCoef = realRay 9 := by
  funext j
  fin_cases j <;> norm_num [linearCombination,baseRows,cubicMiddle,cubicSecondCoef,realRay,ray,Fin.sum_univ_succ]

private theorem squareStarCoord (a : Fin 3) :
    linearCombination (baseRows (sectorBase 4 a)) (squareStarCoef a) = realRay (squareStarRay a) := by
  funext j
  fin_cases a <;> fin_cases j <;>
    norm_num [linearCombination,baseRows,sectorBase,squareStarCoef,squareStarRay,realRay,ray,Fin.sum_univ_succ]

private theorem cubic_first_table (i : Fin 5) (hi : i ≠ 0) :
    ∃ a : Fin 29, ∀ j, (chart a).point j = Function.update cubicBase i 8 j := by
  revert i
  decide

private theorem cubic_second_table (i : Fin 5) (hi : i ≠ 0) :
    ∃ a : Fin 29, ∀ j, (chart a).point j = Function.update cubicMiddle i 9 j := by
  revert i
  decide

private theorem square_star_table (j : Fin 3) (i : Fin 5) (hi : i ≠ if j = 2 then 4 else 2) :
    ∃ a : Fin 29, ∀ k, (chart a).point k = Function.update (sectorBase 4 j) i (squareStarRay j) k := by
  revert j i
  decide

private theorem radial_table (j : Fin 3) :
    ∃ a : Fin 29, ∀ k, (chart a).point k = sectorBase 0 j k := by
  revert j
  decide

private theorem quartic_table (j : Fin 3) (late : Bool) :
    ∃ a : Fin 29, ∀ k, (chart a).point k = quarticBase j late k := by
  revert j late
  decide

private theorem mem_chart_of_table {B : Fin 5 → Fin 11} {w : WeightVector}
    (hw : w ∈ positiveSpan (baseRows B)) (h : ∃ a : Fin 29, ∀ i, (chart a).point i = B i) :
    ∃ a, w ∈ toricCone a := by
  obtain ⟨a,ha⟩ := h
  have hRows : chartRows a = baseRows B := funext (fun i => congrArg realRay (ha i))
  exact ⟨a,by simpa only [toricCone,hRows] using hw⟩

private theorem cubicBase_covered {w : WeightVector} (hw : w ∈ positiveSpan (baseRows cubicBase)) :
    ∃ a, w ∈ toricCone a := by
  obtain ⟨i,_,hi⟩ := starSubdivision_cover (baseRows cubicBase) cubicStarCoef
    (fun i => by fin_cases i <;> norm_num [cubicStarCoef]) ⟨0,by norm_num [cubicStarCoef]⟩ w hw
  rw [cubicStarCoord,← rows_update] at hi
  by_cases h0 : i = 0
  · subst i
    have hMiddle : Function.update cubicBase 0 8 = cubicMiddle := by
      funext k
      fin_cases k <;> rfl
    rw [hMiddle] at hi
    obtain ⟨j,hj,hj'⟩ := starSubdivision_cover (baseRows cubicMiddle) cubicSecondCoef
      (fun i => by fin_cases i <;> norm_num [cubicSecondCoef]) ⟨1,by norm_num [cubicSecondCoef]⟩ w hi
    rw [cubicSecondCoord,← rows_update] at hj'
    have hj0 : j ≠ 0 := by
      rintro rfl
      norm_num [cubicSecondCoef] at hj
    exact mem_chart_of_table hj' (cubic_second_table j hj0)
  · exact mem_chart_of_table hi (cubic_first_table i h0)

private theorem squareSector_covered (j : Fin 3) {w : WeightVector}
    (hw : w ∈ positiveSpan (baseRows (sectorBase 4 j))) : ∃ a, w ∈ toricCone a := by
  obtain ⟨i,hi,hi'⟩ := starSubdivision_cover (baseRows (sectorBase 4 j)) (squareStarCoef j)
    (fun i => by fin_cases j <;> fin_cases i <;> norm_num [squareStarCoef])
    ⟨0,by fin_cases j <;> norm_num [squareStarCoef]⟩ w hw
  have hExcluded : i ≠ if j = 2 then 4 else 2 := by
    rintro rfl
    fin_cases j <;> norm_num [squareStarCoef] at hi
  rw [squareStarCoord,← rows_update] at hi'
  exact mem_chart_of_table hi' (square_star_table j i hExcluded)

/-- Every vector in the closed nonnegative orthant belongs to a
displayed smooth cone of the Newton subdivision. -/
theorem toricCones_cover_nonneg (w : WeightVector) (hw : ∀ i, 0 ≤ w i) : ∃ a, w ∈ toricCone a := by
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 6)) (vertexValue w)
  have hMin (u : Fin 6) : vertexValue w v ≤ vertexValue w u := by
    rw [← hv]
    exact Finset.inf'_le _ (Finset.mem_univ _)
  fin_cases v
  · obtain ⟨j,hj⟩ := square_minimum_mem_sector w hw hMin
    exact squareSector_covered j hj
  · exact cubicBase_covered (cubic_minimum_mem_base w hMin)
  · obtain ⟨j,hj⟩ := radial_minimum_mem_sector w hw hMin
    exact mem_chart_of_table hj (radial_table j)
  · obtain ⟨j,hj⟩ := quartic_minimum_mem_base w hw 0 hMin
    exact mem_chart_of_table hj (quartic_table 0 j)
  · obtain ⟨j,hj⟩ := quartic_minimum_mem_base w hw 1 hMin
    exact mem_chart_of_table hj (quartic_table 1 j)
  · obtain ⟨j,hj⟩ := quartic_minimum_mem_base w hw 2 hMin
    exact mem_chart_of_table hj (quartic_table 2 j)

#print axioms toricCones_cover_nonneg

end
end Mumford.Cubic.Toric
