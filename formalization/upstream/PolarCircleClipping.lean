import MumfordUpstream.CyclicPeriodStraightLiftPolarBox
import MumfordUpstream.RelativeIntervalSubdivision

/-! Affine angular subintervals on the actual branch disk and on its
polar crossing strip. -/

namespace MumfordUpstream

open CategoryTheory Set Metric TopologicalSpace
open Mumford.CyclicPeriodField
open CyclicPeriodCompactCurve

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private abbrev square (R : ℝ) := Icc (-R) R ×ˢ Icc (-R) R
private abbrev strip (R : ℝ) := Ioo (-R) R ×ˢ Ioo (-(R/2)) (R/2)

variable {X : TopCat.{0}}

theorem coordinateIntervalPath_mem_Icc (a b : ℝ) (hab : a ≤ b) (v : TopCat.I) :
    coordinateIntervalPath a b v ∈ Icc a b := by
  change a ≤ (b-a)*v.down.val+a ∧ (b-a)*v.down.val+a ≤ b
  have h := sub_nonneg.mpr hab
  exact ⟨le_add_of_nonneg_left (mul_nonneg h v.down.property.1),by
    linarith only [mul_le_mul_of_nonneg_left v.down.property.2 h]⟩

/-- The counterclockwise circle path with affine angular parameter. -/
def branchDiskCircleArc {r : ℝ} (u : C(ball (0 : ℂ) r, X))
    (q : ℂ) (hq : ‖q‖ < r) (s t : ℝ) : TopCat.I ⟶ X := by
  let f (v : TopCat.I) := q * unitDirection (coordinateIntervalPath s t v)
  have hf (v : TopCat.I) : f v ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff,show f v = q * Complex.exp ((coordinateIntervalPath s t v : ℝ) * Complex.I) from rfl,
      norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hq
  have hF : Continuous f := continuous_const.mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (coordinateIntervalPath s t).hom.continuous).mul continuous_const))
  exact TopCat.ofHom ⟨fun v => u ⟨f v,hf v⟩,u.continuous.comp (hF.subtype_mk _)⟩

@[simp]
theorem branchDiskCircleArc_angle {r : ℝ} (u : C(ball (0 : ℂ) r, X))
    (q : ℂ) (hq : ‖q‖ < r) (s t : ℝ) (v : TopCat.I) :
    ∃ hv : q * unitDirection (coordinateIntervalPath s t v) ∈ ball (0 : ℂ) r,
      branchDiskCircleArc u q hq s t v =
        u ⟨q * unitDirection (coordinateIntervalPath s t v),hv⟩ := by
  exact ⟨_,rfl⟩

/-- Within a circle path, affine subdivision is literal clipping of the
angular interval. -/
theorem branchDiskCircleArc_subpath {r : ℝ} (u : C(ball (0 : ℂ) r, X))
    (q : ℂ) (hq : ‖q‖ < r) (s t : ℝ) (a b : unitInterval) :
    affineTimePath a b ≫ branchDiskCircleArc u q hq s t =
      branchDiskCircleArc u q hq ((t-s)*a.val+s) ((t-s)*b.val+s) := by
  ext v
  rw [ConcreteCategory.comp_apply]
  obtain ⟨ha,ha'⟩ := branchDiskCircleArc_angle u q hq s t (affineTimePath a b v)
  obtain ⟨hb,hb'⟩ := branchDiskCircleArc_angle u q hq ((t-s)*a.val+s) ((t-s)*b.val+s) v
  rw [ha',hb']
  apply congrArg u
  apply Subtype.ext
  apply congrArg (q * unitDirection ·)
  change (t-s)*((b.val-a.val)*v.down.val+a.val)+s =
    (((t-s)*b.val+s)-((t-s)*a.val+s))*v.down.val+((t-s)*a.val+s)
  ring

/-- Clipping a positively oriented circle arc at two specified angles
gives an ordered time subdivision with those literal angular endpoints. -/
theorem branchDiskCircleArc_cut_atAngles
    {r : ℝ} (u : C(ball (0 : ℂ) r, X)) (q : ℂ) (hq : ‖q‖ < r)
    (s t θ φ : ℝ) (hst : s < t) (hθ : s ≤ θ) (hθφ : θ ≤ φ) (hφ : φ ≤ t) :
    ∃ a b : unitInterval, a ≤ b ∧
      coordinateIntervalPath s t (ULift.up a) = θ ∧
      coordinateIntervalPath s t (ULift.up b) = φ ∧
      affineTimePath a b ≫ branchDiskCircleArc u q hq s t =
        branchDiskCircleArc u q hq θ φ ∧
      affineTimePath 0 a ≫ branchDiskCircleArc u q hq s t =
        branchDiskCircleArc u q hq s θ ∧
      affineTimePath b 1 ≫ branchDiskCircleArc u q hq s t =
        branchDiskCircleArc u q hq φ t := by
  have hpos : 0 < t-s := sub_pos.mpr hst
  let a : unitInterval := ⟨(θ-s)/(t-s),div_nonneg (sub_nonneg.mpr hθ) hpos.le,
    (div_le_one hpos).mpr (sub_le_sub_right (hθφ.trans hφ) s)⟩
  let b : unitInterval := ⟨(φ-s)/(t-s),div_nonneg (sub_nonneg.mpr (hθ.trans hθφ)) hpos.le,
    (div_le_one hpos).mpr (sub_le_sub_right hφ s)⟩
  have ha : (t-s)*a.val+s = θ := by
    change (t-s)*((θ-s)/(t-s))+s = θ
    field_simp [hpos.ne'] <;> ring
  have hb : (t-s)*b.val+s = φ := by
    change (t-s)*((φ-s)/(t-s))+s = φ
    field_simp [hpos.ne'] <;> ring
  have hZero : (t-s)*(0 : unitInterval).val+s = s := by simp
  have hOne : (t-s)*(1 : unitInterval).val+s = t := by simp
  refine ⟨a,b,div_le_div_of_nonneg_right (sub_le_sub_right hθφ s) hpos.le,ha,hb,?_,?_,?_⟩
  · rw [branchDiskCircleArc_subpath,ha,hb]
  · rw [branchDiskCircleArc_subpath,hZero,ha]
  · rw [branchDiskCircleArc_subpath,hb,hOne]

/-- A point on the chosen circle has zero radial coordinate. Its
angular coordinate is determined modulo a full turn. -/
theorem polarCircle_coordinates_iff
    (q : ℂ) (hq : q ≠ 0) (x y t : ℝ) :
    q * Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) = q * unitDirection t ↔
      x = 0 ∧ ∃ n : ℤ, y = t + (n : ℝ)*(2 * Real.pi) := by
  constructor
  · intro h
    have hExp := mul_left_cancel₀ hq h
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hExp
    have hRe := congrArg Complex.re hn
    have hIm := congrArg Complex.im hn
    simp [Complex.mul_re,Complex.mul_im] at hRe hIm
    exact ⟨hRe,⟨n,hIm⟩⟩
  · rintro ⟨rfl,n,hn⟩
    apply congrArg (q * ·)
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨n,?_⟩
    push_cast [hn]
    ring

/-- The same comparison for the actual circular arc in the disk.
The interpretation of its angular parameter is independent of how
the path was subdivided into singular edges. -/
theorem branchDiskCircleArc_polarCoordinates
    {r : ℝ} (u : C(ball (0 : ℂ) r, X)) (hU : Function.Injective u)
    (q : ℂ) (hq₀ : q ≠ 0) (hq : ‖q‖ < r) (s t : ℝ)
    (P : OpenPartialHomeomorph (ℝ × ℝ) X) (R : ℝ)
    (hP : ∀ z ∈ square R,
      ∃ hz : q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I) ∈ ball (0 : ℂ) r,
        P z = u ⟨q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I),hz⟩)
    (z : ℝ × ℝ) (hz : z ∈ square R) (w : TopCat.I) :
    P z = branchDiskCircleArc u q hq s t w ↔
      z.1 = 0 ∧ ∃ n : ℤ, z.2 = coordinateIntervalPath s t w + (n : ℝ)*(2 * Real.pi) := by
  obtain ⟨a,ha⟩ := hP z hz
  obtain ⟨b,hb⟩ := branchDiskCircleArc_angle u q hq s t w
  rw [ha,hb]
  exact ⟨fun h => (polarCircle_coordinates_iff q hq₀ z.1 z.2 _).mp
      (congrArg Subtype.val (hU h)),
    fun h => congrArg u (Subtype.ext ((polarCircle_coordinates_iff q hq₀ z.1 z.2 _).mpr h))⟩

/-- A circle through the center of the polar box is the vertical
coordinate segment. This statement identifies the two actual maps
of the closed interval, so it applies to the singular edge itself. -/
theorem exists_branchDiskCircleArc_in_polar_strip
    {r : ℝ} (u : C(ball (0 : ℂ) r, X)) (q : ℂ) (hq : ‖q‖ < r)
    (P : OpenPartialHomeomorph (ℝ × ℝ) X) (R : ℝ) (hR : 0 < R)
    (hP : ∀ z ∈ square R,
      ∃ hz : q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I) ∈ ball (0 : ℂ) r,
        P z = u ⟨q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I),hz⟩)
    (U : Opens X) (W : Opens U) (e : ↥(strip R) ≃ₜ W)
    (he : ∀ z : strip R, (e z).val.val = P z.val)
    (a b : ℝ) (ha : -(R/2) < a) (hb : b < R/2) (hab : a ≤ b) :
    ∃ path : TopCat.I ⟶ TopCat.of W,
      (e.symm (path 0)).val = (0,a) ∧ (e.symm (path 1)).val = (0,b) ∧
      path ≫ OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceInclusion
        (TopCat.of U) (W : Set U) ≫
        OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceInclusion
          X (U : Set X) = branchDiskCircleArc u q hq a b := by
  let t := coordinateIntervalPath a b
  let s (v : TopCat.I) := ((0 : ℝ),t v)
  have ht (v : TopCat.I) : t v ∈ Icc a b := coordinateIntervalPath_mem_Icc a b hab v
  have hS (v : TopCat.I) : s v ∈ strip R := by
    exact ⟨⟨neg_lt_zero.mpr hR,hR⟩,⟨ha.trans_le (ht v).1,(ht v).2.trans_lt hb⟩⟩
  let path : TopCat.I ⟶ TopCat.of W := TopCat.ofHom
    ⟨fun v => e ⟨s v,hS v⟩,e.continuous.comp ((continuous_const.prodMk t.hom.continuous).subtype_mk _)⟩
  refine ⟨path,?_,?_,?_⟩
  · change (e.symm (e ⟨s 0,hS 0⟩)).val = _
    rw [e.symm_apply_apply]
    exact Prod.ext rfl (coordinateIntervalPath_zero a b)
  · change (e.symm (e ⟨s 1,hS 1⟩)).val = _
    rw [e.symm_apply_apply]
    exact Prod.ext rfl (coordinateIntervalPath_one a b)
  · ext v
    change (e ⟨s v,hS v⟩).val.val = _
    rw [he]
    have hSq : s v ∈ square R := by
      have h := (half_lt_self hR).le
      exact ⟨⟨(neg_lt_zero.mpr hR).le,hR.le⟩,
        ⟨(neg_le_neg h).trans (hS v).2.1.le,(hS v).2.2.le.trans h⟩⟩
    obtain ⟨hs,hs'⟩ := hP (s v) hSq
    obtain ⟨ht',ht''⟩ := branchDiskCircleArc_angle u q hq a b v
    rw [hs',ht'']
    apply congrArg u
    apply Subtype.ext
    change q * Complex.exp ((0 : ℝ) + (t v : ℝ)*Complex.I) =
      q * unitDirection (t v)
    simp [unitDirection]

#print axioms branchDiskCircleArc_subpath
#print axioms branchDiskCircleArc_cut_atAngles
#print axioms branchDiskCircleArc_polarCoordinates
#print axioms exists_branchDiskCircleArc_in_polar_strip

end

end MumfordUpstream
