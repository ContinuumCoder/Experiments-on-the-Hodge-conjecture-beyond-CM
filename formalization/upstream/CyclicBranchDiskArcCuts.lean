import MumfordUpstream.CyclicBranchDiskReplacement
import MumfordUpstream.PolarCircleClipping

/-! Exact angular accounting for the original consecutive circle
arcs, including the wrap at the final ray. -/

namespace MumfordUpstream

open CategoryTheory Metric Set
open CyclicPeriodCompactCurve

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Any strictly interior intersection of a consecutive circular arc
with a branch ray occurs at its angular midpoint. Ray indices are
compared on the unwrapped angular interval. -/
theorem cyclicBranchDiskArc_ray_interior
    (R r : ℝ) (hr : |r| < R) (hr₀ : r ≠ 0)
    (n parity : ℕ) (i : Fin (n+1)) (j : ℕ) (s : TopCat.I)
    (hs₀ : 0 < s.down.val) (hs₁ : s.down.val < 1)
    (h : cyclicBranchDiskArc R r hr n parity i s = branchRayTip R r hr (n+1) j) :
    s.down.val = 1/2 ∧
      ∃ k : ℤ, (2*i.val + parity + 1 : ℤ) = j + k * (2*(n+1)) := by
  let m : ℕ := n+1
  let q : ℕ := 2*i.val+parity
  let A := intervalBranchRayAngle m q
  let B := intervalBranchRayAngle m (q+2)
  let θ := intervalBranchRayAngle m j
  have hPt := congrArg Subtype.val h
  change (r : ℂ) * Complex.exp (((A+(B-A)*s.down.val : ℝ) : ℂ)*Complex.I) =
    (r : ℂ) * Complex.exp ((θ : ℂ)*Complex.I) at hPt
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₀) hPt)
  have hAng := congrArg Complex.im hk
  simp [Complex.mul_im,Complex.mul_re] at hAng
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hA : A = (q : ℝ) * (Real.pi / m) := by simp [A,intervalBranchRayAngle,mul_div_assoc]
  have hB : B = ((q : ℝ)+2) * (Real.pi / m) := by simp [B,intervalBranchRayAngle,mul_div_assoc]
  have hθ : θ = (j : ℝ) * (Real.pi / m) := by simp [θ,intervalBranchRayAngle,mul_div_assoc]
  rw [hA,hB,hθ] at hAng
  have hScale : Real.pi / (m : ℝ) ≠ 0 := div_ne_zero Real.pi_ne_zero hm
  have hNum : (q : ℝ)+2*s.down.val = (j : ℝ)+(k : ℝ)*(2*(m : ℝ)) := by
    apply mul_right_cancel₀ hScale
    calc
      _ = (q : ℝ)*(Real.pi/m) + (((q : ℝ)+2)*(Real.pi/m)-(q : ℝ)*(Real.pi/m))*s.down.val := by ring
      _ = (j : ℝ)*(Real.pi/m)+(k : ℝ)*(2*Real.pi) := hAng
      _ = _ := by field_simp [hm] <;> ring
  have hlo : (q : ℤ) < (j : ℤ)+k*(2*(m : ℤ)) := by
    exact_mod_cast (show (q : ℝ) < (j : ℝ)+(k : ℝ)*(2*(m : ℝ)) by linarith [hNum,hs₀])
  have hhi : (j : ℤ)+k*(2*(m : ℤ)) < (q : ℤ)+2 := by
    exact_mod_cast (show (j : ℝ)+(k : ℝ)*(2*(m : ℝ)) < (q : ℝ)+2 by linarith [hNum,hs₁])
  have hIndex : (q : ℤ)+1 = (j : ℤ)+k*(2*(m : ℤ)) := by omega
  have hIndex' : (q : ℝ)+1 = (j : ℝ)+(k : ℝ)*(2*(m : ℝ)) := by exact_mod_cast hIndex
  refine ⟨by linarith only [hNum,hIndex'],⟨k,?_⟩⟩
  simpa [q,m,Nat.cast_add,Nat.cast_mul] using hIndex

/-- Changing the angular origin of an actual branch-disk arc composes
with the same uniformizer map and preserves its parametrization. -/
theorem branchCircleArc_map_eq_centered {X : TopCat.{0}} (R r a b θ : ℝ)
    (hr : |r| < R) (u : C(ball (0 : ℂ) R, X)) :
    let q := (r : ℂ)*unitDirection θ
    ∀ hq : ‖q‖ < R,
      branchCircleArcInDisk R r a b hr ≫ TopCat.ofHom u =
        branchDiskCircleArc u q hq (a-θ) (b-θ) := by
  intro q hq
  ext s
  rw [ConcreteCategory.comp_apply]
  obtain ⟨h,hEq⟩ := branchDiskCircleArc_angle u q hq (a-θ) (b-θ) s
  rw [hEq]
  apply congrArg u
  apply Subtype.ext
  change (r : ℂ)*unitDirection (a+(b-a)*s.down.val) =
    ((r : ℂ)*unitDirection θ)*unitDirection (((b-θ)-(a-θ))*s.down.val +(a-θ))
  have hAng : a+(b-a)*s.down.val = θ+(((b-θ)-(a-θ))*s.down.val+(a-θ)) := by ring
  rw [hAng]
  simp only [unitDirection,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]

#print axioms cyclicBranchDiskArc_ray_interior
#print axioms branchCircleArc_map_eq_centered

end

end MumfordUpstream

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Metric Set Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- An actual lifted interval meets a fixed circle in any one branch
chart at just the chosen radial time. The proof uses the original
projection and so excludes a later visit by the same lift. -/
theorem compactPeriod_straightLift_circle_uniqueTime
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (i : IncidenceIndex) {r : ℝ}
    (u : C(ball (0 : ℂ) r, schemeComplexPoints (compactPeriodOver b p hp)))
    (hProj : ∀ w : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u w) =
        finiteParameterPoint (branchParameter b p i w.val))
    (a : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
    (σ : ℝ) (hσ : σ ≠ 0)
    (ha : ∀ t : TopCat.I,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
        finiteParameterPoint (p i + (t.down.val : ℂ)*σ))
    (s t : TopCat.I) (x y : ball (0 : ℂ) r)
    (hxs : a s = u x) (hyt : a t = u y) (hNorm : ‖x.val‖ = ‖y.val‖) : s = t := by
  let π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  have hPow (w : TopCat.I) (z : ball (0 : ℂ) r) (hw : a w = u z) :
      (w.down.val : ℂ)*σ = z.val^(ramificationIndex b i) := by
    have he := congrArg π hw
    dsimp only [π] at he
    rw [ha w,hProj z] at he
    exact add_left_cancel (finiteParameterPoint_injective he)
  have hx := congrArg norm (hPow s x hxs)
  have hy := congrArg norm (hPow t y hyt)
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg s.down.property.1,Complex.norm_pow,hNorm] at hx
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg t.down.property.1,Complex.norm_pow] at hy
  exact congrArg ULift.up (Subtype.ext (mul_right_cancel₀ (abs_ne_zero.mpr hσ) (hx.trans hy.symm)))

#print axioms compactPeriod_straightLift_circle_uniqueTime

end

end MumfordUpstream.CyclicPeriodCompactCurve
