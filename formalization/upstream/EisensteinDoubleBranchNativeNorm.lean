import MumfordUpstream.CyclicEisensteinDoubleArcAvoidance
import MumfordUpstream.EisensteinDeckPairingNorm

/-! Actual rational intersection on the compact Eisenstein curve
computes the norm of the same-sheet character average at a double
branch, independently of the initial lifts. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev b := CoverType.eisenstein
private abbrev X := schemePointSpace (compactPeriodOver b p hp)

private theorem periodPathsDifference_class_congr {Y : TopCat.{0}} (a b a' b' : TopCat.I ⟶ Y)
    (hA : a = a') (hB : b = b')
    (h₀ : b 0 = a 0) (h₁ : b 1 = a 1) (h₀' : b' 0 = a' 0) (h₁' : b' 1 = a' 1) :
    ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a b h₀ h₁) =
      ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a' b' h₀' h₁') := by
  subst a'
  subst b'
  rfl

/-- The opposite character products of the three actual same-disk
ordinary pairings at a repeated branch have the expected norm. The
normalization uses degree six, including the global deck coset. -/
theorem exists_compactEisenstein_double_adjacent_pairings_norm
    (K : Type*) [Field K] [CharZero K] (z : K) (hz : z ≠ 1) (hz₃ : z^3 = 1)
    (i : Fin 4) (j k : IncidenceIndex) (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (hJ : p (.inl i)+(σ : ℂ) = p j) (hK : p (.inl i)+(η : ℂ) = p k)
    (a l : TopCat.I ⟶ X p hp) (hSame : l 0 = a 0)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p (.inl i)+(t.down.val : ℂ)*σ))
    (hl : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l t) =
      finiteParameterPoint (p (.inl i)+(t.down.val : ℂ)*η)) :
    let d := stabilizerDeck b p hp (.inl i)
    ∃ u : Fin 3 → ℚ,
      (∀ t : Fin 3,
        let c := a ≫ d 1
        let l' := l ≫ d t.val
        let k' := l ≫ d (t.val+1)
        ∃ (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : k' 0 = l' 0) (k₁ : k' 1 = l' 1),
          u t = compactPeriodCurveIntersection b p hp
            (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
            (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l' k' k₀ k₁))) ∧
      ((∑ q : Fin 3, z^q.val * algebraMap ℚ K (u q)) / 6) *
        ((∑ q : Fin 3, (z⁻¹)^q.val * algebraMap ℚ K (u q)) / 6) =
        (algebraMap ℚ K (polarBoxOrientationScale : ℚ))^2/12 := by
  let I : IncidenceIndex := .inl i
  have hM : ramificationIndex b I = 3 := by
    norm_num [I,b,ramificationIndex,branchExponent,CoverType.firstExponent,CoverType.coverDegree]
  let d := stabilizerDeck b p hp I
  let c := a ≫ d 1
  let L (n : ℕ) := l ≫ d n
  let π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  have hπ (n : ℕ) (x : X p hp) : π (d n x) = π x :=
    compactPeriodDeckPoint_projection b p hp _ _ x
  have hLA (n : ℕ) (t : TopCat.I) : π (L n t) = finiteParameterPoint (p I+(t.down.val : ℂ)*η) :=
    (hπ n (l t)).trans (hl t)
  have hAC : π (a 0) = finiteParameterPoint (p I) := by simpa using ha 0
  obtain ⟨r,hr,chart,hChart,hZero,hProj,hDeck,hUB⟩ :=
    exists_compactPeriod_openBranchDisk_at_point b p hp I (a 0) hAC
  have hDiv (v : IncidenceIndex) : branchExponent b v ∣ branchExponent b I*1 := by
    cases v <;> norm_num [I,b,branchExponent,CoverType.firstExponent]
  obtain ⟨s,_,_,_,_,_,hPos⟩ := exists_compactPeriod_adjacent_deck_pairing_of_placement b p hp
    I j k 1 (by decide) (by omega) (hDiv j) (hDiv k) σ η hσ hη hJ hK a l ha hl
    (fun _ => True) (usualAdjacentRayPlacement _ 1 (by decide) (by omega))
    hr chart hChart hProj hDeck hUB hZero.symm (hSame.trans hZero.symm)
  obtain ⟨t,_,_,_,_,hZeroPair⟩ :=
    exists_compactEisenstein_double_adjacent_avoiding_pairing p hp i j k σ η hσ hη hJ hK a l hSame ha hl
  have hFix (v : IncidenceIndex) (x : X p hp) (hx : π x = finiteParameterPoint (p v)) : d 1 x = x :=
    (compactPeriodPositiveDeckPower_fixes_branch_iff b p hp v x hx (branchExponent b I*1)).mpr (hDiv v)
  have hc₀ : c 0 = a 0 := hFix I _ hAC
  have hc₁ : c 1 = a 1 := hFix j (a 1) (by simpa [hJ] using ha 1)
  have hEnd (n : ℕ) (t : TopCat.I) (v : IncidenceIndex) (ht : π (L n t) = finiteParameterPoint (p v)) :
      L (n+1) t = L n t := by
    change stabilizerDeck b p hp I (n+1) (l t) = L n t
    rw [stabilizerDeck_add]
    exact hFix v _ ht
  have hL₀ (n : ℕ) : L (n+1) 0 = L n 0 := hEnd n 0 I (by simpa using hLA n 0)
  have hL₁ (n : ℕ) : L (n+1) 1 = L n 1 := hEnd n 1 k (by simpa [I,hK] using hLA n 1)
  let A := ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c hc₀ hc₁)
  let B (n : ℕ) := ChainRepresentatives.chainClass _ 1
    (periodPathsDifference (R := ℚ) (L n) (L (n+1)) (hL₀ n) (hL₁ n))
  let P := compactPeriodCurveIntersectionForm b p hp
  let u (n : Fin 3) := P A (B n.val)
  have hLmod (n : ℕ) : L n = L (n%3) := by
    change l ≫ stabilizerDeck b p hp I n = l ≫ stabilizerDeck b p hp I (n%3)
    have h := stabilizerDeck_mod b p hp I n
    rw [hM] at h
    exact congrArg (l ≫ ·) h
  have hBmod (n : ℕ) : B n = B (n%3) := by
    apply periodPathsDifference_class_congr _ _ _ _ (hLmod n)
    have h : (n+1)%3 = ((n%3)+1)%3 := by omega
    exact (hLmod (n+1)).trans ((congrArg L h).trans (hLmod (n%3+1)).symm)
  have hBsum : B 0+B 1+B 2 = 0 := by
    have hLast := periodPathsDifference_class_congr (L 2) (L 3) (L 2) (L 0) rfl (hLmod 3)
      (hL₀ 2) (hL₁ 2) (((hL₀ 1).trans (hL₀ 0)).symm) (((hL₁ 1).trans (hL₁ 0)).symm)
    change B 2 = _ at hLast
    rw [hLast]
    exact periodPathsDifference_cycle_three (L 0) (L 1) (L 2) (hL₀ 0) (hL₁ 0) (hL₀ 1) (hL₁ 1)
  have hSum : ∑ q : Fin 3, u q = 0 := by
    rw [Fin.sum_univ_three]
    change P A (B 0)+P A (B 1)+P A (B 2) = 0
    rw [← map_add,← map_add,hBsum,map_zero]
  let qS : Fin 3 := ⟨s%3,Nat.mod_lt _ (by decide)⟩
  let qT : Fin 3 := ⟨t%3,Nat.mod_lt _ (by decide)⟩
  have hS : u qS = (polarBoxOrientationScale : ℚ) := by
    change P A (B (s%3)) = _
    rw [← hBmod]
    exact hPos
  have hT : u qT = 0 := by
    change P A (B (t%3)) = _
    rw [← hBmod]
    exact hZeroPair
  have hST : qS ≠ qT := by
    intro hEq
    exact (Int.cast_ne_zero.mpr polarBoxOrientationScale_ne_zero) (hS.symm.trans (hEq.symm ▸ hT))
  have hFin : qS.val ≠ qT.val := fun h => hST (Fin.ext h)
  let qU : Fin 3 := ⟨3-qS.val-qT.val,by have := qS.isLt; have := qT.isLt; omega⟩
  have hSU : qS ≠ qU := by
    intro h
    have he := congrArg Fin.val h
    change qS.val = 3-qS.val-qT.val at he
    have h₁ := qS.isLt
    have h₂ := qT.isLt
    omega
  have hTU : qT ≠ qU := by
    intro h
    have he := congrArg Fin.val h
    change qT.val = 3-qS.val-qT.val at he
    have h₁ := qS.isLt
    have h₂ := qT.isLt
    omega
  refine ⟨u,fun q => ⟨hc₀,hc₁,hL₀ q.val,hL₁ q.val,rfl⟩,?_⟩
  apply BranchRayIntersection.normalized_doubleBranch_crossing_norm z hz hz₃
    (fun q => algebraMap ℚ K (u q)) _ qS qT qU hST hSU hTU
  · exact congrArg (algebraMap ℚ K) hS
  · exact (congrArg (algebraMap ℚ K) hT).trans (map_zero _)
  · rw [← map_sum,hSum,map_zero]

#print axioms exists_compactEisenstein_double_adjacent_pairings_norm

end

end MumfordUpstream.CyclicPeriodCompactCurve
