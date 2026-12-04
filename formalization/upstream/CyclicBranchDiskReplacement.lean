import MumfordUpstream.BranchCircleArc
import MumfordUpstream.BranchCyclicArcReplacement
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The cyclic chain replacement uses the literal angular rays of the
finite branch chart. -/

namespace MumfordUpstream

open CategoryTheory Metric Set OAI.AlgebraicTopology.Cohomology.Singular
open CyclicPeriodCompactCurve

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev disk (R : ℝ) := TopCat.of (Metric.ball (0 : ℂ) R)

/-- Point on the angular ray at the chosen radius, inside the branch disk. -/
def branchRayTip (R r : ℝ) (hr : |r| < R) (m j : ℕ) : disk R :=
  ⟨intervalBranchRay m j r,by rw [mem_ball_zero_iff,norm_intervalBranchRay]; exact hr⟩

/-- The arc goes to the next ray of the same parity and is positively
oriented. The last arc keeps its unwrapped endpoint. -/
def cyclicBranchDiskArc (R r : ℝ) (hr : |r| < R) (n parity : ℕ) (i : Fin (n+1)) :
    TopCat.I ⟶ disk R :=
  branchCircleArcInDisk R r (intervalBranchRayAngle (n+1) (2*i.val+parity))
    (intervalBranchRayAngle (n+1) (2*i.val+parity+2)) hr

theorem cyclicBranchDiskArc_zero (R r : ℝ) (hr : |r| < R) (n p : ℕ) (i : Fin (n+1)) :
    cyclicBranchDiskArc R r hr n p i 0 = branchRayTip R r hr (n+1) (2*i.val+p) := by
  apply Subtype.ext
  exact (branchCircleArc_ray_endpoints (n+1) (2*i.val+p) r).1

theorem cyclicBranchDiskArc_one (R r : ℝ) (hr : |r| < R) (n p : ℕ) (i : Fin (n+1)) :
    cyclicBranchDiskArc R r hr n p i 1 =
      branchRayTip R r hr (n+1) (2*(finRotate (n+1) i).val+p) := by
  apply Subtype.ext
  change branchCircleArc r (intervalBranchRayAngle (n+1) (2*i.val+p))
    (intervalBranchRayAngle (n+1) (2*i.val+p+2)) 1 =
    intervalBranchRay (n+1) (2*(finRotate (n+1) i).val+p) r
  rw [(branchCircleArc_ray_endpoints (n+1) (2*i.val+p) r).2]
  by_cases hi : i.val < n
  · have h : (finRotate (n+1) i).val = i.val + 1 := congrArg Fin.val (finRotate_of_lt hi)
    rw [h,show 2*i.val+p+2 = 2*(i.val+1)+p by omega]
  · have h : i = Fin.last n := Fin.ext (by simp; omega)
    rw [h,finRotate_last]
    simp only [Fin.val_last,Fin.val_zero,Nat.mul_zero,zero_add]
    rw [show 2*n+p+2 = p+2*(n+1) by omega,intervalBranchRay_add_turn (Nat.succ_ne_zero n)]

/-- The intervening ray of the other parity is met at a strict
interior point of this actual arc. -/
theorem cyclicBranchDiskArc_interveningRay (R r : ℝ) (hr : |r| < R)
    (n p : ℕ) (i : Fin (n+1)) :
    ∃ t : TopCat.I, 0 < t.down.val ∧ t.down.val < 1 ∧
      cyclicBranchDiskArc R r hr n p i t = branchRayTip R r hr (n+1) (2*i.val+p+1) := by
  let k := 2*i.val+p
  obtain ⟨t,h₀,h₁,ht⟩ := branchCircleArc_at_intermediate_angle r (intervalBranchRayAngle (n+1) k)
    (intervalBranchRayAngle (n+1) (k+2)) (intervalBranchRayAngle (n+1) (k+1))
    (intervalBranchRayAngle_strictMono (Nat.succ_pos n) (by omega))
    (intervalBranchRayAngle_strictMono (Nat.succ_pos n) (by omega))
  exact ⟨t,h₀,h₁,Subtype.ext ht⟩

private theorem character_weight_advance {K : Type*} [Field K] (a c : K) (n : ℕ)
    (ha : a^(n+1) = 1) (i : Fin (n+1)) :
    c * a^(finRotate (n+1) i).val = a * (c * a^i.val) := by
  by_cases hi : i.val < n
  · have h : (finRotate (n+1) i).val = i.val + 1 := congrArg Fin.val (finRotate_of_lt hi)
    rw [h,pow_succ]
    ring
  · have h : i = Fin.last n := Fin.ext (by simp; omega)
    rw [h,finRotate_last]
    change c * a^0 = a * (c * a^n)
    rw [pow_zero,mul_one,mul_left_comm,← pow_succ',ha,mul_one]

/-- The exact ray-to-arc replacement in the uniformizer disk for a
single stabilizer orbit. The constant c records the starting sheet. -/
theorem cyclicBranchDisk_replacement {K : Type} [Field K]
    (R r : ℝ) (hr : |r| < R) [ContractibleSpace (disk R)]
    (n p : ℕ) (a c : K) (ha : a ≠ 1) (ha' : a^(n+1) = 1)
    (ray stem : Fin (n+1) → (TopCat.I ⟶ disk R)) (x : disk R)
    (hRay : ∀ i, ray i 0 = x)
    (hStem : ∀ i, stem i 0 = branchRayTip R r hr (n+1) (2*i.val+p))
    (hOuter : ∀ i, stem i 1 = ray i 1) :
    ∃ z : (Evaluation.singularScalarChains (R := K) (disk R)).X 2,
      (Evaluation.singularScalarChains (R := K) (disk R)).d 2 1 z =
        (∑ i, (c * a^i.val) • periodEdge (R := K) (ray i)) -
          ((∑ i, (c * a^i.val) • periodEdge (R := K) (stem i)) +
            ∑ i, (a / (1-a) * (c * a^i.val)) • periodEdge (R := K) (cyclicBranchDiskArc R r hr n p i)) :=
  branchCyclicArcReplacement_boundary (disk R) (finRotate (n+1)) a ha (fun i => c * a^i.val)
    (character_weight_advance a c n ha') ray stem (cyclicBranchDiskArc R r hr n p)
    x (fun i => branchRayTip R r hr (n+1) (2*i.val+p)) hRay hStem hOuter
    (cyclicBranchDiskArc_zero R r hr n p) (cyclicBranchDiskArc_one R r hr n p)

#print axioms cyclicBranchDiskArc_interveningRay
#print axioms cyclicBranchDisk_replacement

end

end MumfordUpstream
