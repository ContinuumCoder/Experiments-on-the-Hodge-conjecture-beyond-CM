import MumfordUpstream.CyclicBranchDiskArcCuts
import MumfordUpstream.AdjacentIntervalReplacement

/-! The geometric contact conditions for two actual adjacent intervals
follow from opposite real slopes and the chosen branch rays. -/

namespace MumfordUpstream

open CategoryTheory Metric Set
open CyclicPeriodCompactCurve

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- A point on the same radius with an angular coordinate outside
the chosen short arc is absent from the actual compact arc. -/
theorem branchDiskCircleArc_excludes_phase
    {X : TopCat.{0}} {r : ℝ} (u : C(ball (0 : ℂ) r,X)) (hu : Function.Injective u)
    (q : ℂ) (hq₀ : q ≠ 0) (hq : ‖q‖ < r)
    (θ ψ φ : ℝ) (hθψ : θ ≤ ψ) (hθπ : -Real.pi < θ) (hψπ : ψ < Real.pi)
    (hφπ : -Real.pi < φ ∧ φ ≤ Real.pi) (hφ : φ ∉ Icc θ ψ)
    (z : ball (0 : ℂ) r) (hz : z.val = q * unitDirection φ) :
    u z ∉ range (branchDiskCircleArc u q hq θ ψ) := by
  rintro ⟨t,ht⟩
  obtain ⟨h,he⟩ := branchDiskCircleArc_angle u q hq θ ψ t
  rw [he] at ht
  have hEq := congrArg Subtype.val (hu ht)
  rw [hz] at hEq
  have hAngle := coordinateIntervalPath_mem_Icc θ ψ hθψ t
  let η := coordinateIntervalPath θ ψ t
  have hExp : Complex.exp ((η : ℂ)*Complex.I) = Complex.exp ((φ : ℂ)*Complex.I) :=
    mul_left_cancel₀ hq₀ hEq
  have hA : (η : ℂ)*Complex.I = (φ : ℂ)*Complex.I :=
    Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (by simpa [Complex.mul_im] using hθπ.trans_le hAngle.1)
      (by simpa [Complex.mul_im] using hAngle.2.trans hψπ.le)
      (by simpa [Complex.mul_im] using hφπ.1)
      (by simpa [Complex.mul_im] using hφπ.2) hExp
  have hIm := congrArg Complex.im hA
  simp [Complex.mul_im] at hIm
  exact hφ (hIm ▸ hAngle)

end

end MumfordUpstream

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Metric Set Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- At the chosen radius the first lift meets the arc only at its own
tip. The second lift misses it when its tip has a different angular
coordinate outside the interval. -/
theorem compactPeriod_adjacentCircle_contacts
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i : IncidenceIndex)
    {r : ℝ} (u : C(ball (0 : ℂ) r,schemeComplexPoints (compactPeriodOver b p hp)))
    (hu : Function.Injective u)
    (hProj : ∀ z : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u z) =
        finiteParameterPoint (branchParameter b p i z.val))
    (a c : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
    (σ : ℝ) (hσ : σ ≠ 0)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hc : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (c t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (s t : TopCat.I) (x y : ball (0 : ℂ) r)
    (haTip : a s = u x) (hcTip : c t = u y)
    (q : ℂ) (hq₀ : q ≠ 0) (hq : ‖q‖ < r) (hx : x.val = q)
    (θ ψ φ : ℝ) (hθψ : θ ≤ ψ) (hθπ : -Real.pi < θ) (hψπ : ψ < Real.pi)
    (hφπ : -Real.pi < φ ∧ φ ≤ Real.pi) (hφ : φ ∉ Icc θ ψ)
    (hy : y.val = q * unitDirection φ) :
    ∀ w : TopCat.I, branchDiskCircleArc (X := schemePointSpace (compactPeriodOver b p hp)) u q hq θ ψ w
      ∈ range a ∪ range c →
      branchDiskCircleArc (X := schemePointSpace (compactPeriodOver b p hp)) u q hq θ ψ w = a s := by
  intro w hw
  obtain ⟨hz,hValue⟩ := branchDiskCircleArc_angle
    (X := schemePointSpace (compactPeriodOver b p hp)) u q hq θ ψ w
  let z : ball (0 : ℂ) r := ⟨q * unitDirection (coordinateIntervalPath θ ψ w),hz⟩
  have hNormZ : ‖z.val‖ = ‖q‖ := by
    change ‖q * unitDirection (coordinateIntervalPath θ ψ w)‖ = _
    rw [norm_mul,unitDirection,Complex.norm_exp_ofReal_mul_I,mul_one]
  rcases hw with ⟨v,hv⟩ | ⟨v,hv⟩
  · have h := compactPeriod_straightLift_circle_uniqueTime b p hp i u hProj a σ hσ ha
      v s z x (hv.trans hValue) haTip (hNormZ.trans (congrArg norm hx).symm)
    exact hv.symm.trans (congrArg a h)
  · have hY : ‖y.val‖ = ‖q‖ := by
      rw [hy,norm_mul,unitDirection,Complex.norm_exp_ofReal_mul_I,mul_one]
    have h := compactPeriod_straightLift_circle_uniqueTime b p hp i u hProj c σ hσ hc
      v t z y (hv.trans hValue) hcTip (hNormZ.trans hY.symm)
    have he := (congrArg c h).symm.trans hv
    rw [hcTip] at he
    exact False.elim ((branchDiskCircleArc_excludes_phase
      (X := schemePointSpace (compactPeriodOver b p hp)) u hu q hq₀ hq θ ψ φ
      hθψ hθπ hψπ hφπ hφ y hy) ⟨w,he.symm⟩)

#print axioms compactPeriod_adjacentCircle_contacts

end

end MumfordUpstream.CyclicPeriodCompactCurve
