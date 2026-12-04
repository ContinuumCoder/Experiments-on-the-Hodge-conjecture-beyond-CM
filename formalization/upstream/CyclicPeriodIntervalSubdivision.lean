import MumfordUpstream.CyclicPeriodSingularWords
import OAI.AlgebraicTopology.Singular.SubdivisionAffine
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Cutting a period interval has the same effect on integration and on native
singular chains. The chain identity is the boundary of one explicit triangle. -/

namespace Mumford.CyclicPeriodField

open CategoryTheory Opposite Set Convexity MeasureTheory Mumford.Cubic
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Singular.SubdivisionAffine
open scoped Simplicial
open scoped OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def affineTime (u v t : ℝ) : ℝ := (v - u) * t + u

private theorem affineTime_zero (u v : ℝ) : affineTime u v 0 = u := by simp [affineTime]

private theorem affineTime_one (u v : ℝ) : affineTime u v 1 = v := by simp [affineTime]

private theorem affineTime_mem {u v t : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : affineTime u v t ∈ Icc (0:ℝ) 1 := by
  have h : affineTime u v t = (1-t)*u+t*v := by unfold affineTime; ring
  constructor
  · rw [h]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hu.1) (mul_nonneg ht.1 hv.1)
  · have h₀ : 0 ≤ (1-t)*(1-u) := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.2)
    have h₁ : 0 ≤ t*(1-v) := mul_nonneg ht.1 (sub_nonneg.mpr hv.2)
    rw [h]
    nlinarith only [h₀,h₁]

/-- Reparameterize the unit interval by the specified ordered endpoints. -/
def affineTimePath (u v : unitInterval) : TopCat.I ⟶ TopCat.I :=
  TopCat.ofHom ⟨fun t => ULift.up ⟨affineTime u v t.down.val,
    affineTime_mem u.property v.property t.down.property⟩,
    continuous_uliftUp.comp (((continuous_const.mul
      (continuous_subtype_val.comp continuous_uliftDown)).add continuous_const).subtype_mk _)⟩

private theorem triangleTime_mem (a : unitInterval) (w : StdSimplex ℝ (Fin 3)) :
    a.val*w 1+w 2 ∈ Icc (0:ℝ) 1 := by
  have h := StdSimplex.total_of_fintype (w := w)
  rw [Fin.sum_univ_three] at h
  have h₀ := StdSimplex.weights_nonneg (w := w) 0
  have h₁ := StdSimplex.weights_nonneg (w := w) 1
  have h₂ := StdSimplex.weights_nonneg (w := w) 2
  exact ⟨add_nonneg (mul_nonneg a.property.1 h₁) h₂, by
    have ha := mul_le_mul_of_nonneg_right a.property.2 h₁
    linarith⟩

private def triangleTime (a : unitInterval) : C(StdSimplex ℝ (Fin 3), TopCat.I) :=
  ⟨fun w => ULift.up ⟨a.val*w 1+w 2,triangleTime_mem a w⟩,
    continuous_uliftUp.comp (((continuous_const.mul
      (StdSimplex.continuous_weights_apply ℝ 1)).add
      (StdSimplex.continuous_weights_apply ℝ 2)).subtype_mk _)⟩

private theorem oneSimplex_secondWeight (t : TopCat.I) :
    TopCat.stdSimplexHomeomorphI.symm t 1 = t.down.val := by
  change (TopCat.stdSimplexHomeomorphI (TopCat.stdSimplexHomeomorphI.symm t)).down.val = _
  rw [Homeomorph.apply_symm_apply]

private theorem triangleTime_face (a : unitInterval) (t : TopCat.I) (i : Fin 3) :
    triangleTime a (StdSimplex.map i.succAbove (TopCat.stdSimplexHomeomorphI.symm t)) =
      (if i = 0 then affineTimePath a 1 t else if i = 1 then t else affineTimePath 0 a t) := by
  let w := TopCat.stdSimplexHomeomorphI.symm t
  have hw := StdSimplex.total_of_fintype (w := w)
  rw [Fin.sum_univ_two,oneSimplex_secondWeight t] at hw
  fin_cases i
  · have h₁ : (0:Fin 3).succAbove (0:Fin 2) = 1 := by decide
    have h₂ : (0:Fin 3).succAbove (1:Fin 2) = 2 := by decide
    simp only [Fin.zero_eta, ↓reduceIte]
    apply ULift.ext
    apply Subtype.ext
    change a.val * StdSimplex.map (0:Fin 3).succAbove w 1 +
      StdSimplex.map (0:Fin 3).succAbove w 2 = affineTime a 1 t.down.val
    rw [← h₁, stdSimplex_map_apply_injective _ Fin.succAbove_right_injective _,
      ← h₂, stdSimplex_map_apply_injective _ Fin.succAbove_right_injective _,
      oneSimplex_secondWeight t]
    unfold affineTime
    have he : w 0 = 1 - t.down.val := by linarith
    rw [he]
    ring
  · have h₂ : (1:Fin 3).succAbove (1:Fin 2) = 2 := by decide
    simp only [Fin.reduceFinMk, one_ne_zero, ↓reduceIte]
    apply ULift.ext
    apply Subtype.ext
    change a.val * StdSimplex.map (1:Fin 3).succAbove w 1 +
      StdSimplex.map (1:Fin 3).succAbove w 2 = t.down.val
    rw [stdSimplex_map_apply_eq_zero_of_not_mem_range _ _ _ (by decide),
      ← h₂, stdSimplex_map_apply_injective _ Fin.succAbove_right_injective _,
      oneSimplex_secondWeight t]
    ring
  · have h₁ : (2:Fin 3).succAbove (1:Fin 2) = 1 := by decide
    simp only [Fin.reduceFinMk, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide, ↓reduceIte]
    apply ULift.ext
    apply Subtype.ext
    change a.val * StdSimplex.map (2:Fin 3).succAbove w 1 +
      StdSimplex.map (2:Fin 3).succAbove w 2 = affineTime 0 a t.down.val
    rw [stdSimplex_map_apply_eq_zero_of_not_mem_range (2:Fin 3).succAbove w 2 (by decide),
      ← h₁, stdSimplex_map_apply_injective _ Fin.succAbove_right_injective _,
      oneSimplex_secondWeight t]
    simp [affineTime]

variable {R : Type} [CommRing R] {X : TopCat.{0}}

/-- The native singular edge with its original parameterization. -/
def singularPathEdge (P : TopCat.I ⟶ X) : (Evaluation.singularScalarChains (R := R) X).X 1 :=
  ChainDual.simplexChain (TopCat.toSSet.obj X) (TopCat.toSSetObj₁Equiv.symm P)

private def cuttingTriangle (P : TopCat.I ⟶ X) (a : unitInterval) :
    (TopCat.toSSet.obj X) _⦋2⦌ :=
  (X.toSSetObjEquiv (op ⦋2⦌)).symm (P.hom.comp (triangleTime a))

private theorem cuttingTriangle_face (P : TopCat.I ⟶ X) (a : unitInterval) (i : Fin 3) :
    TopCat.toSSetObj₁Equiv ((TopCat.toSSet.obj X).δ i (cuttingTriangle P a)) =
      if i = 0 then affineTimePath a 1 ≫ P else if i = 1 then P else affineTimePath 0 a ≫ P := by
  apply TopCat.ext
  intro t
  have h := ConcreteCategory.congr_hom (singularSimplexTopCatMap_delta X 1 (cuttingTriangle P a) i)
    (TopCat.stdSimplexHomeomorphI.symm t)
  change P.hom (triangleTime a (StdSimplex.map i.succAbove (TopCat.stdSimplexHomeomorphI.symm t))) =
    TopCat.toSSetObj₁Equiv ((TopCat.toSSet.obj X).δ i (cuttingTriangle P a)) t at h
  rw [← h,triangleTime_face]
  split_ifs <;> rfl

private theorem cuttingTriangle_boundary (P : TopCat.I ⟶ X) (a : unitInterval) :
    (Evaluation.singularScalarChains (R := R) X).d 2 1
      (ChainDual.simplexChain (TopCat.toSSet.obj X) (cuttingTriangle P a)) =
      singularPathEdge (affineTimePath 0 a ≫ P) + singularPathEdge (affineTimePath a 1 ≫ P) -
        singularPathEdge P := by
  have face (i : Fin 3) := congrArg TopCat.toSSetObj₁Equiv.symm (cuttingTriangle_face P a i)
  simp only [Equiv.symm_apply_apply] at face
  rw [ChainDual.simplexChain_boundary (n := 1),Fin.sum_univ_three,face 0,face 1,face 2]
  norm_num [singularPathEdge]
  abel

variable {b : CoverType} {p : IncidenceIndex → ℂ}

private theorem affineTime_maps (u v : unitInterval) :
    MapsTo (affineTime u v) (uIcc (0:ℝ) 1) (uIcc (0:ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  exact fun _ ht => affineTime_mem u.property v.property ht

private theorem continuous_affineTime (u v : ℝ) : Continuous (affineTime u v) :=
  (continuous_const.mul continuous_id).add continuous_const

private theorem deriv_affineTime (f : ℝ → ℂ) (u v t : ℝ) :
    deriv (f ∘ affineTime u v) t = (v-u) • deriv f (affineTime u v t) := by
  unfold affineTime
  calc
    _ = (v-u) • deriv (fun x => f (x+u)) ((v-u)*t) :=
      deriv_comp_mul_left (v-u) (fun x => f (x+u)) t
    _ = _ := by rw [deriv_comp_add_const]

/-- The same lifted covering path, restricted to the affine time interval `[u,v]`. -/
def CoverIntervalPath.reparametrize (P : CoverIntervalPath b p) (u v : unitInterval) :
    CoverIntervalPath b p where
  start := P.toTopPath (ULift.up u)
  finish := P.toTopPath (ULift.up v)
  base := P.base ∘ affineTime u v
  lift := P.lift ∘ affineTime u v
  start_eq := by simp [affineTime_zero]; rfl
  finish_eq := by simp [affineTime_one]; rfl
  continuous_base := P.continuous_base.comp (continuous_affineTime u v).continuousOn (affineTime_maps u v)
  continuous_lift := P.continuous_lift.comp (continuous_affineTime u v).continuousOn (affineTime_maps u v)
  differentiable_base := P.differentiable_base.comp
    (((differentiable_const (c := v.val-u.val)).mul differentiable_id).add
      (differentiable_const u.val)).differentiableOn (affineTime_maps u v)
  continuous_velocity := by
    change ContinuousOn (fun t => deriv (P.base ∘ affineTime u v) t) _
    simp_rw [deriv_affineTime]
    exact (continuousOn_const (c := (v.val-u.val : ℝ))).smul (P.continuous_velocity.comp
      (continuous_affineTime u v).continuousOn (affineTime_maps u v))
  avoids_branches := fun _ ht => P.avoids_branches _ (affineTime_maps u v ht)
  covering_eq := fun _ ht => P.covering_eq _ (affineTime_maps u v ht)

private theorem CoverIntervalPath.reparametrize_toTopPath (P : CoverIntervalPath b p) (u v : unitInterval) :
    (P.reparametrize u v).toTopPath = affineTimePath u v ≫ P.toTopPath := by
  apply TopCat.ext
  intro t
  rfl

/-- Reparametrization preserves the time-oriented integral, including the case of a degenerate interval. -/
theorem CoverIntervalPath.integral_reparametrize (P : CoverIntervalPath b p) (u v : unitInterval)
    (q : ℂ → ℂ) : (P.reparametrize u v).integral q =
      ∫ t in u.val..v.val, deriv P.base t * (q (P.base t) / P.lift t) := by
  let f := fun t : ℝ => deriv P.base t * (q (P.base t) / P.lift t)
  change (∫ t in (0:ℝ)..1, deriv (P.base ∘ affineTime u v) t *
      (q (P.base (affineTime u v t)) / P.lift (affineTime u v t))) = _
  simp_rw [deriv_affineTime,smul_mul_assoc]
  change (∫ t in (0:ℝ)..1, (v.val-u.val) • f (affineTime u v t)) = _
  rw [intervalIntegral.integral_smul]
  simpa only [affineTime,mul_one,mul_zero,zero_add,sub_add_cancel] using
    (intervalIntegral.smul_integral_comp_mul_add f (a := (0:ℝ)) (b := 1) (v.val-u.val) u.val)

/-- A cut preserves the actual path period. The integrability premises hold for all
holomorphic numerators on the relevant unbranched chart. -/
theorem CoverIntervalPath.integral_subdivide (P : CoverIntervalPath b p) (a : unitInterval)
    (q : ℂ → ℂ) (h₀ : IntervalIntegrable (fun t => deriv P.base t * (q (P.base t) / P.lift t)) volume 0 a.val)
    (h₁ : IntervalIntegrable (fun t => deriv P.base t * (q (P.base t) / P.lift t)) volume a.val 1) :
    (P.reparametrize 0 a).integral q + (P.reparametrize a 1).integral q = P.integral q := by
  rw [P.integral_reparametrize,P.integral_reparametrize]
  exact intervalIntegral.integral_add_adjacent_intervals h₀ h₁

/-- The same cut of the same path changes its actual singular edge by a boundary.
This applies to the image in the proper normalization as well as to the open cover. -/
theorem CoverIntervalPath.singularChain_subdivide (P : CoverIntervalPath b p) (a : unitInterval)
    (j : TopCat.of (unbranchedCover b p) ⟶ X) :
    ∃ z : (Evaluation.singularScalarChains (R := R) X).X 2,
      (Evaluation.singularScalarChains (R := R) X).d 2 1 z =
        (CoverPeriodWord.segment (P.reparametrize 0 a)).singularChain j +
        (CoverPeriodWord.segment (P.reparametrize a 1)).singularChain j -
        (CoverPeriodWord.segment P).singularChain j := by
  refine ⟨ChainDual.simplexChain (TopCat.toSSet.obj X) (cuttingTriangle (P.toTopPath ≫ j) a), ?_⟩
  rw [cuttingTriangle_boundary]
  change _ = singularPathEdge ((P.reparametrize 0 a).toTopPath ≫ j) +
    singularPathEdge ((P.reparametrize a 1).toTopPath ≫ j) - singularPathEdge (P.toTopPath ≫ j)
  rw [P.reparametrize_toTopPath,P.reparametrize_toTopPath,Category.assoc,Category.assoc]

private theorem affineTimePath_zero_one : affineTimePath 0 1 = 𝟙 _ := by
  apply TopCat.ext
  intro t
  apply ULift.ext
  apply Subtype.ext
  change affineTime 0 1 t.down.val = _
  simp [affineTime]

private theorem affineTimePath_split_at (u v : unitInterval) (huv : u ≤ v) :
    ∃ a : unitInterval, affineTimePath 0 a ≫ affineTimePath 0 v = affineTimePath 0 u ∧
      affineTimePath a 1 ≫ affineTimePath 0 v = affineTimePath u v := by
  have hUV : u.val ≤ v.val := huv
  by_cases hz : v.val = 0
  · have hz' : u.val = 0 := le_antisymm (hUV.trans hz.le) u.property.1
    have eu : u = 0 := Subtype.ext hz'
    have ev : v = 0 := Subtype.ext hz
    subst u v
    refine ⟨0,?_,?_⟩
    · apply TopCat.ext
      intro t
      apply ULift.ext
      apply Subtype.ext
      change affineTime 0 0 (affineTime 0 0 t.down.val) = affineTime 0 0 t.down.val
      simp [affineTime]
    · rw [affineTimePath_zero_one,Category.id_comp]
  · have hv : 0 < v.val := lt_of_le_of_ne v.property.1 (Ne.symm hz)
    let a : unitInterval := ⟨u.val/v.val, div_nonneg u.property.1 v.property.1,
      (div_le_one hv).mpr hUV⟩
    have ha : a.val * v.val = u.val := div_mul_cancel₀ _ hz
    refine ⟨a,?_,?_⟩
    · apply TopCat.ext
      intro t
      apply ULift.ext
      apply Subtype.ext
      change affineTime 0 v (affineTime 0 a t.down.val) = affineTime 0 u t.down.val
      unfold affineTime
      linear_combination t.down.val * ha
    · apply TopCat.ext
      intro t
      apply ULift.ext
      apply Subtype.ext
      change affineTime 0 v (affineTime a 1 t.down.val) = affineTime u v t.down.val
      unfold affineTime
      linear_combination (1-t.down.val) * ha

private theorem prefixes_split_boundary (P : TopCat.I ⟶ X) (u v : unitInterval) (huv : u ≤ v) :
    ∃ z : (Evaluation.singularScalarChains (R := R) X).X 2,
      (Evaluation.singularScalarChains (R := R) X).d 2 1 z =
        singularPathEdge (affineTimePath 0 u ≫ P) + singularPathEdge (affineTimePath u v ≫ P) -
        singularPathEdge (affineTimePath 0 v ≫ P) := by
  obtain ⟨a,h₁,h₂⟩ := affineTimePath_split_at u v huv
  refine ⟨ChainDual.simplexChain (TopCat.toSSet.obj X)
    (cuttingTriangle (affineTimePath 0 v ≫ P) a),?_⟩
  rw [cuttingTriangle_boundary,← Category.assoc,← Category.assoc,h₁,h₂]

private theorem finite_cut_boundary (P : TopCat.I ⟶ X) (t : ℕ → unitInterval)
    (hzero : t 0 = 0) (ht : Monotone t) (m : ℕ) :
    ∃ z : (Evaluation.singularScalarChains (R := R) X).X 2,
      (Evaluation.singularScalarChains (R := R) X).d 2 1 z =
        (∑ k ∈ Finset.range (m+1), singularPathEdge (affineTimePath (t k) (t (k+1)) ≫ P)) -
        singularPathEdge (affineTimePath 0 (t (m+1)) ≫ P) := by
  induction m with
  | zero => exact ⟨0,by simp [hzero]⟩
  | succ m ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := prefixes_split_boundary (R := R) P (t (m+1)) (t (m+1+1)) (ht (Nat.le_succ _))
    refine ⟨z+w,?_⟩
    rw [map_add,hz,hw,
      Finset.sum_range_succ (f := fun k => singularPathEdge (R := R)
        (affineTimePath (t k) (t (k+1)) ≫ P)) (m+1)]
    abel

/-- Arbitrary continuous singular paths have the same affine subdivision boundary. -/
theorem singularPathEdge_finite_subdivide (P : TopCat.I ⟶ X)
    (t : ℕ → unitInterval) (n : ℕ) (hzero : t 0 = 0) (hone : t (n+1) = 1) (ht : Monotone t) :
    ∃ z : (Evaluation.singularScalarChains (R := R) X).X 2,
      (Evaluation.singularScalarChains (R := R) X).d 2 1 z =
        (∑ k ∈ Finset.range (n+1), singularPathEdge (affineTimePath (t k) (t (k+1)) ≫ P)) -
        singularPathEdge P := by
  simpa only [hone, affineTimePath_zero_one, Category.id_comp] using
    finite_cut_boundary (R := R) P t hzero ht n

/-- Every finite ordered partition replaces the actual path by its affine pieces
up to one native singular boundary, in any ambient space. -/
theorem CoverIntervalPath.singularChain_finite_subdivide (P : CoverIntervalPath b p)
    (t : ℕ → unitInterval) (n : ℕ) (hzero : t 0 = 0) (hone : t (n+1) = 1) (ht : Monotone t)
    (j : TopCat.of (unbranchedCover b p) ⟶ X) :
    ∃ z : (Evaluation.singularScalarChains (R := R) X).X 2,
      (Evaluation.singularScalarChains (R := R) X).d 2 1 z =
        (∑ k ∈ Finset.range (n+1),
          (CoverPeriodWord.segment (P.reparametrize (t k) (t (k+1)))).singularChain j) -
        (CoverPeriodWord.segment P).singularChain j := by
  obtain ⟨z,hz⟩ := singularPathEdge_finite_subdivide (R := R) (P.toTopPath ≫ j) t n hzero hone ht
  refine ⟨z,?_⟩
  have he (k : ℕ) : (CoverPeriodWord.segment (P.reparametrize (t k) (t (k+1)))).singularChain
      (R := R) j = singularPathEdge (affineTimePath (t k) (t (k+1)) ≫ P.toTopPath ≫ j) := by
    change singularPathEdge ((P.reparametrize (t k) (t (k+1))).toTopPath ≫ j) = _
    rw [P.reparametrize_toTopPath,Category.assoc]
  change _ = (∑ k ∈ Finset.range (n+1),
    (CoverPeriodWord.segment (P.reparametrize (t k) (t (k+1)))).singularChain j) -
    singularPathEdge (P.toTopPath ≫ j)
  simpa only [he] using hz

/-- The same finite ordered partition preserves the actual period integral. -/
theorem CoverIntervalPath.integral_finite_subdivide (P : CoverIntervalPath b p)
    (t : ℕ → unitInterval) (n : ℕ) (hzero : t 0 = 0) (hone : t (n+1) = 1) (q : ℂ → ℂ)
    (hint : ∀ k < n+1,
      IntervalIntegrable (fun x => deriv P.base x * (q (P.base x)/P.lift x)) volume (t k).val (t (k+1)).val) :
    (∑ k ∈ Finset.range (n+1), (P.reparametrize (t k) (t (k+1))).integral q) = P.integral q := by
  simp_rw [P.integral_reparametrize]
  have h := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [hzero,hone] at h
  exact h

private def uniformTimeGrid (n k : ℕ) : unitInterval :=
  ⟨min ((k:ℝ)/((n:ℝ)+1)) 1,
    le_min (div_nonneg (Nat.cast_nonneg k) (by positivity)) zero_le_one, min_le_right _ _⟩

private theorem uniformTimeGrid_monotone (n : ℕ) : Monotone (uniformTimeGrid n) := by
  intro k l h
  have hc : (k:ℝ) ≤ (l:ℝ) := Nat.cast_le.mpr h
  exact min_le_min_right _ (div_le_div_of_nonneg_right hc (show 0 ≤ (n:ℝ)+1 by positivity))

private theorem uniformTimeGrid_val (n k : ℕ) (h : k ≤ n+1) :
    (uniformTimeGrid n k).val = (k:ℝ)/((n:ℝ)+1) := by
  apply min_eq_left
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast h

private theorem uniformTimeGrid_zero (n : ℕ) : uniformTimeGrid n 0 = 0 := by
  apply Subtype.ext
  rw [uniformTimeGrid_val n 0 (Nat.zero_le _)]
  simp

private theorem uniformTimeGrid_last (n : ℕ) : uniformTimeGrid n (n+1) = 1 := by
  apply Subtype.ext
  rw [uniformTimeGrid_val n (n+1) le_rfl, Nat.cast_add, Nat.cast_one, div_self (by positivity)]
  rfl

private theorem uniformTimeGrid_width (n k : ℕ) (hk : k < n+1) :
    (uniformTimeGrid n (k+1)).val - (uniformTimeGrid n k).val = 1/((n:ℝ)+1) := by
  rw [uniformTimeGrid_val n (k+1) (Nat.succ_le_of_lt hk),
    uniformTimeGrid_val n k hk.le,Nat.cast_add,Nat.cast_one,← sub_div]
  congr 1
  ring

/-- Each path has a finite affine subdivision subordinate to any given open
cover of its image. This uses a Lebesgue number for the pullback cover of its
actual compact time interval, so the pieces are the same ones as in the chain
and period formulas. -/
theorem exists_topPath_finite_subdivision_subordinate (P : TopCat.I ⟶ X)
    {ι : Type} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hCover : ∀ s : TopCat.I, ∃ i, P s ∈ U i) :
    ∃ (t : ℕ → unitInterval) (n : ℕ), t 0 = 0 ∧ t (n+1) = 1 ∧ Monotone t ∧
      ∀ k < n+1, ∃ i, ∀ s : TopCat.I, (affineTimePath (t k) (t (k+1)) ≫ P) s ∈ U i := by
  let f : unitInterval → X := fun s => P (ULift.up s)
  have hf : Continuous f := P.hom.continuous.comp continuous_uliftUp
  let V (i : ι) : Set unitInterval := f ⁻¹' U i
  have hV (i : ι) : IsOpen (V i) := (hU i).preimage hf
  have hVcover : (Set.univ : Set unitInterval) ⊆ ⋃ i, V i := by
    intro s _
    obtain ⟨i,hi⟩ := hCover (ULift.up s)
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨δ,hδ,hL⟩ := lebesgue_number_lemma_of_metric isCompact_univ hV hVcover
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let t := uniformTimeGrid n
  refine ⟨t,n,uniformTimeGrid_zero n,uniformTimeGrid_last n,uniformTimeGrid_monotone n,?_⟩
  intro k hk
  obtain ⟨i,hi⟩ := hL (t k) (Set.mem_univ _)
  refine ⟨i,fun s => ?_⟩
  have hm : t k ≤ t (k+1) := uniformTimeGrid_monotone n (Nat.le_succ k)
  have hm' : (t k).val ≤ (t (k+1)).val := hm
  let r := (affineTimePath (t k) (t (k+1)) s).down
  have hr : r ∈ Metric.ball (t k) δ := by
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
    change |affineTime (t k) (t (k+1)) s.down.val - (t k).val| < δ
    unfold affineTime
    rw [add_sub_cancel_right,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hm') s.down.property.1)]
    have hw := uniformTimeGrid_width n k hk
    change (t (k+1)).val - (t k).val = 1/((n:ℝ)+1) at hw
    rw [hw]
    calc
      _ ≤ 1/((n:ℝ)+1) := mul_le_of_le_one_right (by positivity) s.down.property.2
      _ < δ := hn
  have h := hi hr
  change f r ∈ U i at h
  exact h

theorem CoverIntervalPath.exists_finite_subdivision_subordinate (P : CoverIntervalPath b p)
    {ι : Type} (U : ι → Set (unbranchedCover b p)) (hU : ∀ i, IsOpen (U i))
    (hCover : ∀ s : TopCat.I, ∃ i, P.toTopPath s ∈ U i) :
    ∃ (t : ℕ → unitInterval) (n : ℕ), t 0 = 0 ∧ t (n+1) = 1 ∧ Monotone t ∧
      ∀ k < n+1, ∃ i, ∀ s : TopCat.I, (P.reparametrize (t k) (t (k+1))).toTopPath s ∈ U i := by
  obtain ⟨t,n,hzero,hone,ht,hsub⟩ := exists_topPath_finite_subdivision_subordinate P.toTopPath U hU hCover
  refine ⟨t,n,hzero,hone,ht,?_⟩
  intro k hk
  rw [P.reparametrize_toTopPath]
  exact hsub k hk

#print axioms CoverIntervalPath.integral_subdivide
#print axioms CoverIntervalPath.singularChain_subdivide
#print axioms CoverIntervalPath.singularChain_finite_subdivide
#print axioms CoverIntervalPath.integral_finite_subdivide
#print axioms CoverIntervalPath.exists_finite_subdivision_subordinate

end

end Mumford.CyclicPeriodField
