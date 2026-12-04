import MumfordUpstream.CyclicPeriodIntervalSubdivision
import Mumford.CyclicPeriodAnalyticChart
import Mumford.CyclicPeriodDiskReplacement

/-! A path can be partitioned into literal analytic covering sheets. On the
same finite subdivision, its period is the sum of local primitive differences. -/

namespace Mumford.CyclicPeriodField

open CategoryTheory MeasureTheory Mumford.Cubic Polynomial Set
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {b : CoverType} {p : IncidenceIndex → ℂ}

/-- The graph of the analytic branch over its specified disk in the actual cover. -/
def UnbranchedAnalyticDisk.sheet (D : UnbranchedAnalyticDisk b p) : Set (unbranchedCover b p) :=
  {z | z.val.1 ∈ Metric.ball D.center D.radius ∧ z.val.2 = D.root z.val.1}

/-- A single branch graph is open in the cover. Its complement over the same
disk consists of the finitely many other possible values of the root ratio. -/
theorem UnbranchedAnalyticDisk.isOpen_sheet (D : UnbranchedAnalyticDisk b p) : IsOpen D.sheet := by
  let B := Metric.ball D.center D.radius
  let U : Set (unbranchedCover b p) := {z | z.val.1 ∈ B}
  have hU : IsOpen U := Metric.isOpen_ball.preimage continuous_subtype_val.fst
  let ratio (z : U) := z.val.val.2 / D.root z.val.val.1
  have hB (z : U) : z.val.val.1 ∈ B := z.property
  have ht : Continuous (fun z : U => z.val.val.1) :=
    (continuous_subtype_val.comp continuous_subtype_val).fst
  have hy : Continuous (fun z : U => z.val.val.2) :=
    (continuous_subtype_val.comp continuous_subtype_val).snd
  have hRoot : Continuous (fun z : U => D.root z.val.val.1) :=
    continuousOn_univ.mp ((show ContinuousOn D.root B from
      fun z hz => (D.root_analytic z hz).continuousAt.continuousWithinAt).comp ht.continuousOn
        (fun z _ => hB z))
  have hRatio : Continuous ratio := hy.div hRoot (fun z => D.root_ne_zero (hB z))
  have hPow (z : U) : ratio z ^ b.coverDegree = 1 := by
    change (z.val.val.2 / D.root z.val.val.1)^b.coverDegree = 1
    rw [div_pow,z.val.property.2,← D.covering_eq _ (hB z),div_self]
    exact pow_ne_zero _ (D.root_ne_zero (hB z))
  let bad : Set ℂ := {z | z ^ b.coverDegree = 1 ∧ z ≠ 1}
  have hBad : bad.Finite := by
    have hN : (X^b.coverDegree-C (1:ℂ) : ℂ[X]) ≠ 0 :=
      (monic_X_pow_sub_C _ b.coverDegree_ne_zero).ne_zero
    apply (finite_setOfPred_isRoot hN).subset
    intro z hz
    change IsRoot (X^b.coverDegree-C (1:ℂ) : ℂ[X]) z
    simpa only [Polynomial.IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using hz.1
  have he : Subtype.val '' (ratio ⁻¹' badᶜ) = D.sheet := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hOne : ratio w = 1 := by
        by_contra hn
        exact hw ⟨hPow w,hn⟩
      refine ⟨hB w,?_⟩
      simpa only [one_mul,ratio] using (div_eq_iff (D.root_ne_zero (hB w))).mp hOne
    · rintro ⟨hz,hq⟩
      refine ⟨⟨z,hz⟩,?_,rfl⟩
      have hOne : ratio ⟨z,hz⟩ = 1 := by
        change z.val.2 / D.root z.val.1 = 1
        rw [hq,div_self (D.root_ne_zero hz)]
      intro h
      exact h.2 hOne
  rw [← he]
  exact hU.isOpenMap_subtype_val _ (hBad.isClosed.isOpen_compl.preimage hRatio)

private theorem sheet_support (P : CoverIntervalPath b p) (D : UnbranchedAnalyticDisk b p)
    (h : ∀ s : TopCat.I, P.toTopPath s ∈ D.sheet) :
    MapsTo P.base (uIcc (0:ℝ) 1) (Metric.ball D.center D.radius) ∧
    EqOn P.lift (D.root ∘ P.base) (uIcc (0:ℝ) 1) := by
  have H (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :=
    h (ULift.up ⟨t,by simpa only [uIcc_of_le zero_le_one] using ht⟩)
  exact ⟨fun t ht => (H t ht).1,fun t ht => (H t ht).2⟩

/-- The path decomposition uses actual analytic branch disks of the Kummer cover.
Each piece has a genuine holomorphic primitive for the numerator in question. -/
theorem CoverIntervalPath.exists_disk_primitive_subdivision (P : CoverIntervalPath b p)
    (q : ℂ → ℂ) (hq : ∀ z ∉ range p, DifferentiableAt ℂ q z) :
    ∃ (t : ℕ → unitInterval) (n : ℕ), t 0 = 0 ∧ t (n+1) = 1 ∧ Monotone t ∧
      ∀ k < n+1, ∃ (D : UnbranchedAnalyticDisk b p) (F : ℂ → ℂ),
        let Pk := P.reparametrize (t k) (t (k+1))
        (∀ s : TopCat.I, Pk.toTopPath s ∈ D.sheet) ∧
        (∀ z ∈ Metric.ball D.center D.radius, HasDerivAt F (q z/D.root z) z) ∧
        Pk.integral q = F (Pk.base 1) - F (Pk.base 0) := by
  have hCover (s : TopCat.I) : ∃ D : UnbranchedAnalyticDisk b p, P.toTopPath s ∈ D.sheet := by
    obtain ⟨D,hD⟩ := exists_unbranchedAnalyticDisk_through b p (P.toTopPath s)
    refine ⟨D,?_⟩
    rw [← hD]
    exact ⟨Metric.mem_ball_self D.radius_pos,rfl⟩
  obtain ⟨t,n,hZero,hOne,hMono,hSub⟩ :=
    P.exists_finite_subdivision_subordinate _ UnbranchedAnalyticDisk.isOpen_sheet hCover
  refine ⟨t,n,hZero,hOne,hMono,?_⟩
  intro k hk
  obtain ⟨D,hD⟩ := hSub k hk
  let Pk := P.reparametrize (t k) (t (k+1))
  have hQ : DifferentiableOn ℂ q (Metric.ball D.center D.radius) := fun z hz =>
    (hq z (D.avoids_branches z hz)).differentiableWithinAt
  have hRoot : DifferentiableOn ℂ D.root (Metric.ball D.center D.radius) := fun z hz =>
    (D.root_analytic z hz).differentiableAt.differentiableWithinAt
  obtain ⟨F,hF⟩ := (hQ.div hRoot (fun z hz => D.root_ne_zero hz)).isExactOn_ball
  obtain ⟨hBase,hLift⟩ := sheet_support Pk D hD
  exact ⟨D,F,hD,hF,coverInterval_integral_eq_diskPrimitive D Pk q F hQ.continuousOn hF hBase hLift⟩

/-- A single partition computes the actual path integral by local primitive differences
and preserves the native singular chain modulo a boundary in every ambient space. -/
theorem CoverIntervalPath.exists_primitive_sum_and_singular_boundary {R : Type} [CommRing R] {Y : TopCat}
    (P : CoverIntervalPath b p) (q : ℂ → ℂ) (hq : ∀ z ∉ range p, DifferentiableAt ℂ q z)
    (j : TopCat.of (unbranchedCover b p) ⟶ Y) :
    ∃ (t : ℕ → unitInterval) (n : ℕ) (D : Fin (n+1) → UnbranchedAnalyticDisk b p)
      (F : Fin (n+1) → ℂ → ℂ),
      t 0 = 0 ∧ t (n+1) = 1 ∧ Monotone t ∧
      (∀ k, (∀ s : TopCat.I, (P.reparametrize (t k) (t (k.val+1))).toTopPath s ∈ (D k).sheet) ∧
        (∀ z ∈ Metric.ball (D k).center (D k).radius, HasDerivAt (F k) (q z/(D k).root z) z)) ∧
      P.integral q = (∑ k : Fin (n+1),
        (F k ((P.reparametrize (t k) (t (k.val+1))).base 1) -
          F k ((P.reparametrize (t k) (t (k.val+1))).base 0))) ∧
      ∃ z : (Evaluation.singularScalarChains (R := R) Y).X 2,
        (Evaluation.singularScalarChains (R := R) Y).d 2 1 z =
          (∑ k ∈ Finset.range (n+1),
            (CoverPeriodWord.segment (P.reparametrize (t k) (t (k+1)))).singularChain j) -
          (CoverPeriodWord.segment P).singularChain j := by
  obtain ⟨t,n,hZero,hOne,hMono,hSub⟩ := P.exists_disk_primitive_subdivision q hq
  choose D F hData using fun k : Fin (n+1) => hSub k.val k.isLt
  have hLift (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : P.lift s ≠ 0 := by
    intro h
    apply unbranched_coverEvaluation_ne_zero b p (P.base s) (P.avoids_branches s hs)
    rw [← P.covering_eq s hs,h,zero_pow b.coverDegree_ne_zero]
  have hQ : ContinuousOn q (range p)ᶜ := fun z hz => (hq z hz).continuousAt.continuousWithinAt
  have hF : ContinuousOn (fun s => deriv P.base s * (q (P.base s) / P.lift s)) (uIcc (0:ℝ) 1) :=
    P.continuous_velocity.mul ((hQ.comp P.continuous_base P.avoids_branches).div P.continuous_lift hLift)
  have ht (k : ℕ) : (t k).val ∈ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact (t k).property
  have hNumerical := P.integral_finite_subdivide t n hZero hOne q
    (fun k _ => (hF.mono (uIcc_subset_uIcc (ht k) (ht (k+1)))).intervalIntegrable)
  refine ⟨t,n,D,F,hZero,hOne,hMono,fun k => ⟨(hData k).1,(hData k).2.1⟩,?_,
    P.singularChain_finite_subdivide t n hZero hOne hMono j⟩
  rw [← Fin.sum_univ_eq_sum_range] at hNumerical
  rw [← hNumerical]
  exact Finset.sum_congr rfl fun k _ => (hData k).2.2

#print axioms UnbranchedAnalyticDisk.isOpen_sheet
#print axioms CoverIntervalPath.exists_disk_primitive_subdivision
#print axioms CoverIntervalPath.exists_primitive_sum_and_singular_boundary

end

end Mumford.CyclicPeriodField
