import MumfordUpstream.CyclicPeriodCompactBranchDisk
import MumfordUpstream.CyclicPeriodAnalyticBettiRestriction

/-! The branch uniformizer converts the native deck transformation
into literal rotation of a disk, including its ramification centre. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Set Metric Topology Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i : IncidenceIndex)

private abbrev disk (r : ℝ) := ↥(ball (0 : ℂ) r)

private theorem rotated_mem {r : ℝ} (a : ℂ) (ha : ‖a‖ = 1) (s : disk r) :
    a * s.val ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, norm_mul, ha, one_mul]
  exact mem_ball_zero_iff.mp s.property

def finiteBranchDiskRotate {r : ℝ} (a : ℂ) (ha : ‖a‖ = 1) : C(disk r, disk r) :=
  ⟨fun s => ⟨a * s.val, rotated_mem a ha s⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

theorem branchRotation_coverDegree_eq_one {a : ℂ} (ha : a ^ ramificationIndex b i = 1) :
    a ^ b.coverDegree = 1 := by
  rw [← index_mul_branchExponent b i, pow_mul, ha, one_pow]

private theorem branchParameter_rotate {a : ℂ} (ha : a ^ ramificationIndex b i = 1) (s : ℂ) :
    branchParameter b p i (a * s) = branchParameter b p i s := by
  simp [branchParameter, mul_pow, ha]

theorem finiteParameterPoint_injective : Function.Injective finiteParameterPoint := by
  intro x y h
  let f := finiteParameterChartOver
  let : IsOpenImmersion f.left := ProjectiveLine.chartMap_isOpenImmersion ℂ false
  let a := affineSchemePointEquiv ℂ[X] (Polynomial.aeval x)
  let c := affineSchemePointEquiv ℂ[X] (Polynomial.aeval y)
  have he : a.left ≫ f.left = c.left ≫ f.left := congrArg (fun z => z.left) h
  have ha : a = c := Over.OverMorphism.ext ((cancel_mono f.left).mp he)
  have ha' := (affineSchemePointEquiv ℂ[X]).injective ha
  simpa only [Polynomial.aeval_X] using DFunLike.congr_fun ha' Polynomial.X

/-- At each finite branch value the actual compact cover has an
injective continuous disk parametrization. A root of unity of the
local ramification order acts by multiplying the uniformizer. -/
theorem exists_equivariant_finiteBranchDisk :
    ∃ (r : ℝ) (_hr : 0 < r)
      (u : C(disk r, schemeComplexPoints (compactPeriodOver b p hp))),
      Function.Injective u ∧
      (∀ s : disk r,
        schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
          finiteParameterPoint (branchParameter b p i s.val)) ∧
      (∀ (a : ℂ) (ha : a ^ ramificationIndex b i = 1)
        (hNorm : ‖a‖ = 1) (s : disk r),
        schemeComplexPoints.map
          (compactPeriodDeckOver b p hp a (branchRotation_coverDegree_eq_one b i ha)).hom (u s) =
          u (finiteBranchDiskRotate a hNorm s)) ∧
      ∀ (s : disk r), s.val ≠ 0 → ∃ z : unbranchedCover b p,
        u s = compactPeriodPathInclusion b p hp z := by
  obtain ⟨r, hr, g, P, c, hc, _, hcoord⟩ := finiteBranchChart_equation b p hp i
  have ht (s : finitePuncturedDisk r) : (c s).val.1 = branchParameter b p i s.val :=
    congrArg Prod.fst (hcoord s).1
  obtain ⟨u, hu, hu₀⟩ := exists_finiteBranchDiskExtension b p hp i hr c ht
  let X := schemeComplexPoints (compactPeriodOver b p hp)
  let : T2Space X := compactPeriodPoints_t2Space b p hp
  let : T2Space ↥(schemeComplexPointsFunctor.obj (compactPeriodOver b p hp)) :=
    compactPeriodPoints_t2Space b p hp
  let q := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  let ad (s : disk r) (hs : s.val ≠ 0) : finitePuncturedDisk r := ⟨s.val, s.property, hs⟩
  have hU (s : disk r) (hs : s.val ≠ 0) :
      u s = compactPeriodPathInclusion b p hp (c (ad s hs)) := hu (ad s hs)
  have hT (s : disk r) : q (u s) = finiteParameterPoint (branchParameter b p i s.val) := by
    change schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) = _
    by_cases hs : s.val = 0
    · have he : s = ⟨0, mem_ball_self hr⟩ := Subtype.ext hs
      rw [he, hu₀, branchParameter_at_zero]
    · rw [hU s hs, compactPeriodProjection_pathInclusion, ht]
  have hzero (s t : disk r) (he : u s = u t) (hs : s.val = 0) : t.val = 0 := by
    have ht' := congrArg q he
    rw [hT, hT] at ht'
    have hparam := finiteParameterPoint_injective ht'
    rw [hs, branchParameter_at_zero, branchParameter] at hparam
    exact eq_zero_of_pow_eq_zero (add_left_cancel (hparam.symm.trans (add_zero _).symm))
  refine ⟨r, hr, u, ?_, hT, ?_, fun s hs => ⟨c (ad s hs), hU s hs⟩⟩
  · intro s t he
    by_cases hs : s.val = 0
    · exact Subtype.ext (hs.trans (hzero s t he hs).symm)
    · have ht' : t.val ≠ 0 := fun ht' => hs (hzero t s he.symm ht')
      rw [hU s hs, hU t ht'] at he
      have h := hc ((compactPeriodPathInclusion_isOpenEmbedding b p hp).injective he)
      exact Subtype.ext (congrArg (fun z : finitePuncturedDisk r => z.val) h)
  · intro a ha hNorm x
    let R := finiteBranchDiskRotate (r := r) a hNorm
    let hA := branchRotation_coverDegree_eq_one b i ha
    let D := schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp a hA).hom
    have hd : Dense {s : disk r | s.val ≠ 0} :=
      (dense_compl_singleton (0 : ℂ)).preimage
        (isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap)
    have he : D.hom ∘ u = u ∘ R := by
      apply Continuous.ext_on hd (D.hom.continuous.comp u.continuous) (u.continuous.comp R.continuous)
      intro s hs
      have han : a ≠ 0 := norm_ne_zero_iff.mp (hNorm.symm ▸ one_ne_zero)
      have hs' : (R s).val ≠ 0 := mul_ne_zero han hs
      have hDeck (z : unbranchedCover b p) :
          D (compactPeriodPathInclusion b p hp z) =
            compactPeriodPathInclusion b p hp (unbranchedPeriodRotate b p a hA z) := by
        have h := ConcreteCategory.congr_hom (unbranchedPeriodInclusion_deck b p hp a hA) z
        exact h
      change D (u s) = u (R s)
      rw [hU s hs, hU (R s) hs', hDeck]
      apply congrArg (compactPeriodPathInclusion b p hp)
      apply Subtype.ext
      change ((c (ad s hs)).val.1, a * (c (ad s hs)).val.2) = (c (ad (R s) hs')).val
      rw [(hcoord _).1, (hcoord _).1]
      change (branchParameter b p i s.val, a * (s.val * g (branchParameter b p i s.val))) =
        (branchParameter b p i (a * s.val), (a * s.val) * g (branchParameter b p i (a * s.val)))
      rw [branchParameter_rotate b p i ha, mul_assoc]
    change D (u x) = u (R x)
    exact congrFun he x

#print axioms exists_equivariant_finiteBranchDisk

end

end MumfordUpstream.CyclicPeriodCompactCurve
