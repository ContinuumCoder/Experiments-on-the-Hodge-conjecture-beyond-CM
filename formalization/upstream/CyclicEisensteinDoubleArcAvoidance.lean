import MumfordUpstream.CyclicEisensteinAdjacentPairing
import MumfordUpstream.CyclicPeriodArcAvoidance

/-! One of the three same-disk alignments at a double Eisenstein
branch gives a disjoint regularization, hence zero intersection. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev b := CoverType.eisenstein
private abbrev X := schemePointSpace (compactPeriodOver b p hp)

theorem exists_compactEisenstein_double_adjacent_avoiding_pairing
    (i : Fin 4) (j k : IncidenceIndex) (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (hJ : p (.inl i)+(σ : ℂ) = p j) (hK : p (.inl i)+(η : ℂ) = p k)
    (a l : TopCat.I ⟶ X p hp) (hSame : l 0 = a 0)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p (.inl i)+(t.down.val : ℂ)*σ))
    (hl : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l t) =
      finiteParameterPoint (p (.inl i)+(t.down.val : ℂ)*η)) :
    ∃ n : ℕ,
      let d := stabilizerDeck b p hp (.inl i)
      let c := a ≫ d 1
      let l' := l ≫ d n
      let k' := l ≫ d (n+1)
      ∃ (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : k' 0 = l' 0) (k₁ : k' 1 = l' 1),
      compactPeriodCurveIntersection b p hp
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l' k' k₀ k₁)) = 0 := by
  let I : IncidenceIndex := .inl i
  let m := ramificationIndex b I
  have hm : m = 3 := by
    norm_num [m,I,b,ramificationIndex,branchExponent,CoverType.firstExponent,CoverType.coverDegree]
  let d := stabilizerDeck b p hp I
  have hA₀ : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a 0) =
      finiteParameterPoint (p I) := by simpa using ha 0
  obtain ⟨r,hr,u,hu,hu₀,hProj,hDeck,hUnbranched⟩ :=
    exists_compactPeriod_openBranchDisk_at_point b p hp I (a 0) hA₀
  obtain ⟨A,_,hAp,_,_,ka,hKa,hParityA,hCutA⟩ :=
    exists_compactPeriodStraightInterval_radius_cut b p hp I hr u hu hProj a hu₀.symm σ hσ.ne' ha
  obtain ⟨B,_,hBp,_,_,kl,hKl,hParityL,hCutL⟩ :=
    exists_compactPeriodStraightInterval_radius_cut b p hp I hr u hu hProj l (hSame.trans hu₀.symm) η hη.ne hl
  rw [if_pos hσ] at hParityA
  rw [if_neg (not_lt.mpr hη.le)] at hParityL
  have hka : ka < 6 := by
    change ka < 2*m at hKa
    simpa only [hm] using hKa
  have hkl : kl < 6 := by
    change kl < 2*m at hKl
    simpa only [hm] using hKl
  obtain ⟨n,hN,_⟩ := eisenstein_double_adjacent_ray_placement ka kl hka hkl hParityA hParityL
  let ρ := min A B/2
  have hMin : 0 < min A B := lt_min hAp hBp
  have hρ : 0 < ρ := half_pos hMin
  have hρA : ρ < A := (half_lt_self hMin).trans_le (min_le_left _ _)
  have hρB : ρ < B := (half_lt_self hMin).trans_le (min_le_right _ _)
  obtain ⟨hIn,ta,_,_,_,hTa,_⟩ := hCutA ρ hρ hρA
  obtain ⟨_,tl,_,htl,_,hTl,hShortL⟩ := hCutL ρ hρ hρB
  let c : TopCat.I ⟶ X p hp := a ≫ d 1
  let l' : TopCat.I ⟶ X p hp := l ≫ d (n+2)
  let k' : TopCat.I ⟶ X p hp := l ≫ d ((n+2)+1)
  let Z (w : ℕ) := branchRayTip r ρ hIn m w
  have hStep (a : TopCat.I ⟶ X p hp) (t : TopCat.I) (k v : ℕ) (h : a t = u (Z k)) :
      (a ≫ d v) t = u (Z (k+2*v)) := by
    change d v (a t) = _
    rw [h]
    exact compactPeriodPositiveDeckStabilizerPower_rayTip b p hp I hIn u hDeck v k
  have hTc : c ta = u (Z (ka+2)) := hStep a ta ka 1 hTa
  have hTl' : l' tl = u (Z (kl+2*(n+2))) := hStep l tl kl (n+2) hTl
  have hTk' : k' tl = u (Z (kl+2*((n+2)+1))) := hStep l tl kl ((n+2)+1) hTl
  have hRange (v : ℕ) (w : TopCat.I) (hw : w.down.val ≤ tl.down.val) : d v (l w) ∈ range u := by
    obtain ⟨z,hz⟩ := hShortL w hw
    let e := stabilizerScalar b I v
    have hE : e^m = 1 := by
      change (positivePrimitiveDeckRoot b ^ (branchExponent b I*v)) ^ m = 1
      rw [← pow_mul,show (branchExponent b I*v)*m = b.coverDegree*v by
        change (branchExponent b I*v)*ramificationIndex b I = b.coverDegree*v
        rw [← index_mul_branchExponent b I]; ring,pow_mul,(positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one,one_pow]
    have hNorm : ‖e‖ = 1 := by
      change ‖positivePrimitiveDeckRoot b^(branchExponent b I*v)‖ = 1
      rw [norm_pow,(positivePrimitiveDeckRoot_isPrimitive b).norm'_eq_one b.coverDegree_ne_zero,one_pow]
    exact ⟨finiteBranchDiskRotate e hNorm z,
      (hDeck e hE hNorm z).symm.trans (congrArg (d v : X p hp → X p hp) hz)⟩
  have hDeckProj (v : ℕ) (x : X p hp) :
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (d v x) =
        schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x :=
    compactPeriodDeckPoint_projection b p hp _ _ x
  have hFix (j : IncidenceIndex) (x : X p hp)
      (hx : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x = finiteParameterPoint (p j)) :
      d 1 x = x := by
    change compactPeriodPositiveDeck b p hp 2 x = x
    exact (compactPeriodPositiveDeckPower_fixes_branch_iff b p hp j x hx 2).mpr
      (by cases j <;> norm_num [branchExponent,CoverType.firstExponent,b])
  have hc (t : TopCat.I) : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (c t) =
      finiteParameterPoint (p I+(t.down.val : ℂ)*σ) := (hDeckProj 1 (a t)).trans (ha t)
  have hl' (t : TopCat.I) : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l' t) =
      finiteParameterPoint (p I+(t.down.val : ℂ)*η) := (hDeckProj (n+2) (l t)).trans (hl t)
  have hk' (t : TopCat.I) : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (k' t) =
      finiteParameterPoint (p I+(t.down.val : ℂ)*η) := (hDeckProj ((n+2)+1) (l t)).trans (hl t)
  have h₀ : c 0 = a 0 := hFix I _ hA₀
  have h₁ : c 1 = a 1 := hFix j (a 1) (by simpa [hJ] using ha 1)
  have hKclose (t : TopCat.I) (v : IncidenceIndex)
      (ht : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l' t) =
        finiteParameterPoint (p v)) : k' t = l' t := by
    change stabilizerDeck b p hp I ((n+2)+1) (l t) = l' t
    rw [stabilizerDeck_add]
    exact hFix v _ ht
  have hk₀ : k' 0 = l' 0 := hKclose 0 I (by simpa using hl' 0)
  have hk₁ : k' 1 = l' 1 := hKclose 1 k (by simpa [I,hK] using hl' 1)
  refine ⟨n+2,h₀,h₁,hk₀,hk₁,?_⟩
  let q := intervalBranchRay 3 (ka+3) ρ
  have hqNorm : ‖q‖ = ρ := (norm_intervalBranchRay ..).trans (abs_of_pos hρ)
  have hq₀ : q ≠ 0 := norm_pos_iff.mp (hqNorm.symm ▸ hρ)
  have hq : ‖q‖ < r := hqNorm.symm ▸ ((abs_of_pos hρ) ▸ hIn)
  obtain ⟨hZa,hZc,hZl,hZk⟩ := eisenstein_double_adjacent_avoiding_rays ka kl n hN ρ
  exact compactPeriodCurveIntersection_adjacent_avoiding_arc b p hp I a c l' k' h₀ h₁ hk₀ hk₁ σ η
    hσ hη ha hc hl' hk' hr u hu hProj q hq₀ hq 0 (2*Real.pi/3) Real.pi (-(Real.pi/3))
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    ⟨by linarith [Real.pi_pos],le_rfl⟩ ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    (fun h => by have h' := h.2; linarith only [h',Real.pi_pos])
    (fun h => by have h' := h.1; linarith only [h',Real.pi_pos]) ta ta tl tl htl htl
    (Z ka) (Z (ka+2)) (Z (kl+2*(n+2))) (Z (kl+2*((n+2)+1)))
    (by change intervalBranchRay m ka ρ = _; rw [hm]; exact hZa)
    (by change intervalBranchRay m (ka+2) ρ = _; rw [hm]; exact hZc)
    (by change intervalBranchRay m (kl+2*(n+2)) ρ = _; rw [hm]; exact hZl)
    (by change intervalBranchRay m (kl+2*((n+2)+1)) ρ = _; rw [hm]; exact hZk)
    hTa hTc hTl' hTk' (hRange (n+2)) (hRange ((n+2)+1))

#print axioms exists_compactEisenstein_double_adjacent_avoiding_pairing

end

end MumfordUpstream.CyclicPeriodCompactCurve
