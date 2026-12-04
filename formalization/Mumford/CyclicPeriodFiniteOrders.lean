import Mumford.CyclicPeriodBranchCharts
import Mathlib.Analysis.Meromorphic.Order

/-! Exact orders of the meromorphic differential pullbacks on the
finite branch charts. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- The coefficient of the chart pullback of `(A(t)/D(t)) dt/y^k`. -/
def finiteBranchDifferentialCoefficient (a : ℂ) (m k : ℕ) (A D : ℂ[X]) (u : ℂ → ℂ)
    (s : ℂ) : ℂ :=
  A.eval (a + s^m) * ((m : ℂ) * s^(m-1)) / (D.eval (a + s^m) * (s*u s)^k)

def finiteBranchDifferentialOrder (a : ℂ) (m k : ℕ) (A D : ℂ[X]) : ℤ :=
  ((m * A.rootMultiplicity a + (m-1) : ℕ) : ℤ) - (m * D.rootMultiplicity a : ℕ) - k

private theorem finiteBranchDifferentialCoefficient_meromorphic (a : ℂ) (m k : ℕ)
    (A D : ℂ[X]) (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) :
    MeromorphicAt (finiteBranchDifferentialCoefficient a m k A D u) 0 := by
  have hT : AnalyticAt ℂ (fun s : ℂ => a+s^m) 0 := analyticAt_const.add (analyticAt_id.pow _)
  have hP (P : ℂ[X]) : AnalyticAt ℂ (fun s => P.eval (a+s^m)) 0 :=
    (polynomial_eval_analyticAt P _).comp hT
  have hLeft := (hP A).mul (analyticAt_const.mul (analyticAt_id.pow (m-1)) :
    AnalyticAt ℂ (fun s : ℂ => (m:ℂ)*s^(m-1)) 0)
  have hRight := (hP D).mul ((analyticAt_id.mul hu).pow k)
  exact hLeft.meromorphicAt.div hRight.meromorphicAt

/-- Polynomial divisibility at the marked point gives the actual
meromorphic order after ramification. -/
theorem finiteBranchDifferentialCoefficient_order (a : ℂ) (m k : ℕ) (hm : 0 < m)
    (A D : ℂ[X]) (hA : A ≠ 0) (hD : D ≠ 0) (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0)
    (hu₀ : u 0 ≠ 0) :
    meromorphicOrderAt (finiteBranchDifferentialCoefficient a m k A D u) 0 =
      (finiteBranchDifferentialOrder a m k A D : WithTop ℤ) := by
  let T (s : ℂ) := a + s^m
  have hT : AnalyticAt ℂ T 0 := analyticAt_const.add (analyticAt_id.pow _)
  have hT₀ : T 0 = a := by simp [T,zero_pow (Nat.ne_of_gt hm)]
  have hZ (s : ℂ) : T s - a = s^m := by dsimp [T]; ring
  have hM : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hG (P : ℂ[X]) : AnalyticAt ℂ (fun s => P.eval (T s)) 0 :=
    (polynomial_eval_analyticAt P _).comp hT
  have hF := finiteBranchDifferentialCoefficient_meromorphic a m k A D u hu
  apply (meromorphicOrderAt_eq_int_iff hF).mpr
  obtain ⟨B,hAB,hB⟩ := A.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hA a
  obtain ⟨E,hDE,hE⟩ := D.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hD a
  have hB₀ : B.eval (T 0) ≠ 0 := by
    rw [hT₀]
    exact fun h => hB (dvd_iff_isRoot.mpr h)
  have hE₀ : E.eval (T 0) ≠ 0 := by
    rw [hT₀]
    exact fun h => hE (dvd_iff_isRoot.mpr h)
  let g (s : ℂ) := (m : ℂ) * B.eval (T s) / (E.eval (T s) * (u s)^k)
  have hg : AnalyticAt ℂ g 0 :=
    (analyticAt_const.mul (hG B)).div ((hG E).mul (hu.pow k))
      (mul_ne_zero hE₀ (pow_ne_zero _ hu₀))
  refine ⟨g,hg,div_ne_zero (mul_ne_zero hM hB₀) (mul_ne_zero hE₀ (pow_ne_zero _ hu₀)),?_⟩
  have hS : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hn (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 ≠ 0) :
      ∀ᶠ s in 𝓝[≠] (0:ℂ), f s ≠ 0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hf.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hf₀))
  filter_upwards [hS,hn _ (hG E) hE₀,hn _ hu hu₀] with s hs hEs hus
  have hABs : A.eval (T s) = s^(m*A.rootMultiplicity a) * B.eval (T s) := by
    calc
      A.eval (T s) = ((X - C a) ^ A.rootMultiplicity a * B).eval (T s) := congrArg (eval (T s)) hAB
      _ = _ := by rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C,hZ,←pow_mul]
  have hDEs : D.eval (T s) = s^(m*D.rootMultiplicity a) * E.eval (T s) := by
    calc
      D.eval (T s) = ((X - C a) ^ D.rootMultiplicity a * E).eval (T s) := congrArg (eval (T s)) hDE
      _ = _ := by rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C,hZ,←pow_mul]
  change (A.eval (T s) * ((m : ℂ) * s^(m-1))) / (D.eval (T s) * (s*u s)^k) =
    (s - 0) ^ finiteBranchDifferentialOrder a m k A D * g s
  rw [hABs,hDEs,mul_pow,sub_zero,finiteBranchDifferentialOrder,zpow_sub₀ hs,zpow_sub₀ hs,
    zpow_natCast,zpow_natCast,zpow_natCast,pow_add]
  dsimp only [g]
  field_simp [hs,hEs,hus]

/-- The chart coefficient extends holomorphically if and only if its
computed order is nonnegative. -/
theorem finiteBranchDifferentialCoefficient_extends_iff (a : ℂ) (m k : ℕ) (hm : 0 < m)
    (A D : ℂ[X]) (hA : A ≠ 0) (hD : D ≠ 0) (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0)
    (hu₀ : u 0 ≠ 0) :
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ finiteBranchDifferentialCoefficient a m k A D u =ᶠ[𝓝[≠] 0] g) ↔
      0 ≤ finiteBranchDifferentialOrder a m k A D := by
  have hF := finiteBranchDifferentialCoefficient_meromorphic a m k A D u hu
  rw [← hF.meromorphicOrderAt_nonneg_iff,
    finiteBranchDifferentialCoefficient_order a m k hm A D hA hD u hu hu₀]
  exact WithTop.coe_le_coe

/-- The inverse deck character forbids every finite pole of the numerator
function, even at a ramified point. -/
theorem firstCharacter_finiteBranchOrder_nonneg_iff (b : CoverType) (p : IncidenceIndex → ℂ)
    (i : IncidenceIndex) (A D : ℂ[X]) :
    0 ≤ finiteBranchDifferentialOrder (p i) (ramificationIndex b i) 1 A D ↔
      D.rootMultiplicity (p i) ≤ A.rootMultiplicity (p i) := by
  cases b <;> cases i <;>
    simp [finiteBranchDifferentialOrder,ramificationIndex,branchExponent,CoverType.coverDegree,
      CoverType.firstExponent] <;> omega

/-- The opposite character requires one further zero only at the double
branch of the Eisenstein cover. -/
theorem oppositeCharacter_finiteBranchOrder_nonneg_iff (b : CoverType) (p : IncidenceIndex → ℂ)
    (i : IncidenceIndex) (A D : ℂ[X]) :
    0 ≤ finiteBranchDifferentialOrder (p i) (ramificationIndex b i) (b.coverDegree-1) A D ↔
      D.rootMultiplicity (p i) + oppositeBranchExponent b i ≤ A.rootMultiplicity (p i) := by
  cases b <;> cases i <;>
    simp [finiteBranchDifferentialOrder,ramificationIndex,branchExponent,oppositeBranchExponent,
      CoverType.coverDegree,CoverType.firstExponent] <;> omega

/-- At an unramified finite point the covering coordinate is an analytic
unit. The order is then the difference of the two root multiplicities. -/
theorem unramifiedDifferentialCoefficient_extends_iff (a : ℂ) (k : ℕ) (A D : ℂ[X])
    (hA : A ≠ 0) (hD : D ≠ 0) (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (hu₀ : u 0 ≠ 0) :
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      (fun s => A.eval (a+s) / (D.eval (a+s) * (u s)^k)) =ᶠ[𝓝[≠] 0] g) ↔
      D.rootMultiplicity a ≤ A.rootMultiplicity a := by
  let f := finiteBranchDifferentialCoefficient a 1 0 A D u
  let g (s : ℂ) := (u s)^k
  have hf : MeromorphicAt f 0 := finiteBranchDifferentialCoefficient_meromorphic a 1 0 A D u hu
  have hg : AnalyticAt ℂ g 0 := hu.pow k
  have hg₀ : g 0 ≠ 0 := pow_ne_zero _ hu₀
  have hG : meromorphicOrderAt g 0 = 0 := by
    change _ = ((0:ℤ) : WithTop ℤ)
    exact (meromorphicOrderAt_eq_int_iff hg.meromorphicAt).mpr ⟨g,hg,hg₀,
      Filter.Eventually.of_forall (fun _ => by simp)⟩
  have he : (fun s => A.eval (a+s) / (D.eval (a+s) * (u s)^k)) = f / g := by
    funext s
    simp [f,g,finiteBranchDifferentialCoefficient,Pi.div_apply,div_div]
  rw [he,← (hf.div hg.meromorphicAt).meromorphicOrderAt_nonneg_iff,
    meromorphicOrderAt_div hf hg.meromorphicAt,hG,sub_zero]
  change 0 ≤ meromorphicOrderAt (finiteBranchDifferentialCoefficient a 1 0 A D u) 0 ↔ _
  rw [finiteBranchDifferentialCoefficient_order a 1 0 (by decide) A D hA hD u hu hu₀]
  change ((0:ℤ):WithTop ℤ) ≤ _ ↔ _
  rw [WithTop.coe_le_coe]
  simp [finiteBranchDifferentialOrder]

#print axioms finiteBranchDifferentialCoefficient_order
#print axioms finiteBranchDifferentialCoefficient_extends_iff
#print axioms firstCharacter_finiteBranchOrder_nonneg_iff
#print axioms oppositeCharacter_finiteBranchOrder_nonneg_iff
#print axioms unramifiedDifferentialCoefficient_extends_iff

end

end Mumford.CyclicPeriodField
