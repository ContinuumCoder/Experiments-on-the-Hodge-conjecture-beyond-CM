import Mumford.CyclicPeriodUnbranchedAlgebra
import Mumford.CyclicPeriodCoveringMap
import Mumford.CyclicPeriodAnalyticPotential
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.LocalizationPointTopology

/-! # Complex points of the unbranched Gaussian and Eisenstein curves -/

namespace Mumford.CyclicPeriodField

open CategoryTheory Polynomial Mumford.Cubic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

private abbrev R := UnbranchedBaseRing
private abbrev A := UnbranchedCoverRing
private abbrev g (b : CoverType) (p : IncidenceIndex → ℂ) := coverBranchPolynomial b p
private abbrev q := unbranchedEquation

private def polynomialPoint (t : ℂ) : affineComplexPoints ℂ[X] := Polynomial.aeval t

private theorem polynomialPoint_eval (t : ℂ) (f : ℂ[X]) : polynomialPoint t f = f.eval t := by
  rw [polynomialPoint, Polynomial.aeval_def]
  exact Polynomial.eval₂_id

private theorem polynomialPoint_reconstruct (x : affineComplexPoints ℂ[X]) : polynomialPoint (x X) = x := by
  apply Polynomial.algHom_ext
  exact Polynomial.aeval_X _

private theorem continuous_polynomialPoint : Continuous polynomialPoint := by
  apply (affineComplexPoints.continuous_iff _).mpr
  intro a
  simpa only [polynomialPoint_eval] using a.continuous

private theorem eval_zero_at_branch (b : CoverType) (p : IncidenceIndex → ℂ) (i : IncidenceIndex) :
    (g b p).eval (p i) = 0 := by
  have h : branchExponent b i ≠ 0 := by cases b <;> cases i <;> simp [branchExponent, CoverType.firstExponent]
  change (coverBranchPolynomial b p).eval (p i) = 0
  rw [coverBranchPolynomial_at_branch _ _ i, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
    sub_self, zero_pow h, zero_mul]

private def puncturedPoint (b : CoverType) (p : IncidenceIndex → ℂ) (t : unbranchedBase p) :
    affineComplexPoints.principalOpen (g b p) :=
  ⟨polynomialPoint t.val, by
    change polynomialPoint t.val (g b p) ≠ 0
    rw [polynomialPoint_eval]
    exact unbranched_coverEvaluation_ne_zero b p t.val t.property⟩

private theorem continuous_puncturedPoint (b : CoverType) (p : IncidenceIndex → ℂ) :
    Continuous (puncturedPoint b p) :=
  (continuous_polynomialPoint.comp continuous_subtype_val).subtype_mk _

private def baseEval (b : CoverType) (p : IncidenceIndex → ℂ) (t : unbranchedBase p) :
    affineComplexPoints (R b p) :=
  (affineComplexPoints.localizationPointHomeomorph (g b p)).symm (puncturedPoint b p t)

private theorem baseEval_algebraMap (b : CoverType) (p : IncidenceIndex → ℂ)
    (t : unbranchedBase p) (a : ℂ[X]) : baseEval b p t (algebraMap ℂ[X] (R b p) a) = a.eval t.val := by
  let e := affineComplexPoints.localizationPointHomeomorph (g b p)
  have h := congrArg (fun z : affineComplexPoints.principalOpen (g b p) => z.val a)
    (e.apply_symm_apply (puncturedPoint b p t))
  exact h.trans (polynomialPoint_eval t.val a)

private theorem continuous_baseEval (b : CoverType) (p : IncidenceIndex → ℂ) : Continuous (baseEval b p) :=
  (affineComplexPoints.localizationPointHomeomorph (g b p)).symm.continuous.comp (continuous_puncturedPoint b p)

private def basePoint (b : CoverType) (p : IncidenceIndex → ℂ) (x : affineComplexPoints (R b p)) : unbranchedBase p := by
  let χ := x.comp (Algebra.algHom ℂ ℂ[X] (R b p))
  refine ⟨χ X, ?_⟩
  rintro ⟨i, hi⟩
  have hn : χ (g b p) ≠ 0 := (affineComplexPoints.localizationPointHomeomorph (g b p) x).property
  rw [← polynomialPoint_reconstruct χ, polynomialPoint_eval, ← hi, eval_zero_at_branch] at hn
  exact hn rfl

private theorem baseEval_basePoint (b : CoverType) (p : IncidenceIndex → ℂ) (x : affineComplexPoints (R b p)) :
    baseEval b p (basePoint b p x) = x := by
  apply (affineComplexPoints.localizationPointHomeomorph (g b p)).injective
  rw [baseEval, Homeomorph.apply_symm_apply]
  apply Subtype.ext
  let χ := x.comp (Algebra.algHom ℂ ℂ[X] (R b p))
  change polynomialPoint (χ X) = χ
  exact polynomialPoint_reconstruct χ

private theorem basePoint_baseEval (b : CoverType) (p : IncidenceIndex → ℂ) (x : unbranchedBase p) :
    basePoint b p (baseEval b p x) = x := by
  apply Subtype.ext
  exact (baseEval_algebraMap b p x X).trans eval_X

/-- The complex points of the principal localization are the original
punctured base, with parameter evaluated at the polynomial generator. -/
def unbranchedBaseAffineHomeomorph (b : CoverType) (p : IncidenceIndex → ℂ) :
    affineComplexPoints (R b p) ≃ₜ unbranchedBase p where
  toFun := basePoint b p
  invFun := baseEval b p
  left_inv := baseEval_basePoint b p
  right_inv := basePoint_baseEval b p
  continuous_toFun := (affineComplexPoints.continuous_eval (algebraMap ℂ[X] (R b p) X)).subtype_mk _
  continuous_invFun := continuous_baseEval b p

private theorem radicand_coe (b : CoverType) (p : IncidenceIndex → ℂ) :
    (unbranchedRadicand b p : R b p) = algebraMap ℂ[X] (R b p) (g b p) :=
  (IsLocalization.Away.algebraMap_isUnit (S := R b p) (g b p)).unit_spec

private def baseRestriction (b : CoverType) (p : IncidenceIndex → ℂ) (x : affineComplexPoints (A b p)) :
   affineComplexPoints (R b p) := x.comp (AdjoinRoot.ofAlgHom ℂ (q b p))

private def parameterFunction (b : CoverType) (p : IncidenceIndex → ℂ) : A b p :=
  AdjoinRoot.of (q b p) (algebraMap ℂ[X] (R b p) X)

private def coverPoint (b : CoverType) (p : IncidenceIndex → ℂ) (x : affineComplexPoints (A b p)) :
    unbranchedCover b p := by
  let ρ := baseRestriction b p x
  let χ : affineComplexPoints ℂ[X] := ρ.comp (Algebra.algHom ℂ ℂ[X] (R b p))
  let t := x (parameterFunction b p)
  let y := x (AdjoinRoot.root (q b p))
  have hχ : polynomialPoint t = χ := polynomialPoint_reconstruct χ
  have hρ : ρ (algebraMap ℂ[X] (R b p) (g b p)) = (g b p).eval t := by
    exact (congrArg (fun r : affineComplexPoints ℂ[X] => r (g b p)) hχ).symm.trans (polynomialPoint_eval _ _)
  refine ⟨(t, y), ?_, ?_⟩
  · rintro ⟨i, hi⟩
    have hn := (IsLocalization.Away.algebraMap_isUnit (S := R b p) (g b p)).map ρ.toMonoidHom |>.ne_zero
    change ρ (algebraMap ℂ[X] (R b p) (g b p)) ≠ 0 at hn
    change p i = t at hi
    rw [hρ, ← hi, eval_zero_at_branch] at hn
    exact hn rfl
  · have h := congrArg (fun a : A b p => x a) (AdjoinRoot.mk_self : AdjoinRoot.mk (q b p) (q b p) = 0)
    change x (AdjoinRoot.mk (q b p)
      (X ^ b.coverDegree - C (unbranchedRadicand b p : R b p))) = x 0 at h
    rw [map_sub, map_pow, ← AdjoinRoot.root, map_sub, map_pow, AdjoinRoot.mk_C, map_zero] at h
    change y ^ b.coverDegree - ρ (unbranchedRadicand b p : R b p) = 0 at h
    rw [radicand_coe, hρ] at h
    exact sub_eq_zero.mp h

private theorem coverEval_equation (b : CoverType) (p : IncidenceIndex → ℂ) (x : unbranchedCover b p) :
    (q b p).eval₂ (baseEval b p (unbranchedProjection b p x)) x.val.2 = 0 := by
  change (X ^ b.coverDegree - C (unbranchedRadicand b p : R b p) : (R b p)[X]).eval₂
    (baseEval b p (unbranchedProjection b p x)) x.val.2 = 0
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, radicand_coe]
  change x.val.2 ^ b.coverDegree - baseEval b p (unbranchedProjection b p x) (algebraMap ℂ[X] (R b p) (g b p)) = 0
  rw [baseEval_algebraMap]
  exact sub_eq_zero.mpr x.property.2

private def coverEval (b : CoverType) (p : IncidenceIndex → ℂ) (x : unbranchedCover b p) :
    affineComplexPoints (A b p) :=
  AdjoinRoot.liftAlgHom (q b p) (baseEval b p (unbranchedProjection b p x)) x.val.2 (coverEval_equation b p x)

private theorem coverPoint_coverEval (b : CoverType) (p : IncidenceIndex → ℂ) (x : unbranchedCover b p) :
    coverPoint b p (coverEval b p x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · change coverEval b p x (AdjoinRoot.of (q b p) (algebraMap ℂ[X] (R b p) X)) = x.val.1
    rw [coverEval, AdjoinRoot.liftAlgHom_of, baseEval_algebraMap, eval_X]
    rfl
  · exact AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem coverEval_coverPoint (b : CoverType) (p : IncidenceIndex → ℂ) (x : affineComplexPoints (A b p)) :
    coverEval b p (coverPoint b p x) = x := by
  apply AdjoinRoot.algHom_ext'
  · let t := unbranchedProjection b p (coverPoint b p x)
    have h : baseEval b p t = baseRestriction b p x := by
      apply (affineComplexPoints.localizationPointHomeomorph (g b p)).injective
      rw [baseEval, Homeomorph.apply_symm_apply]
      apply Subtype.ext
      let ρ := (baseRestriction b p x).comp (Algebra.algHom ℂ ℂ[X] (R b p))
      change polynomialPoint (ρ X) = ρ
      exact polynomialPoint_reconstruct ρ
    apply AlgHom.ext
    intro a
    change coverEval b p (coverPoint b p x) (AdjoinRoot.of (q b p) a) = baseRestriction b p x a
    rw [coverEval, AdjoinRoot.liftAlgHom_of, h]
  · exact AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem continuous_coverPoint (b : CoverType) (p : IncidenceIndex → ℂ) : Continuous (coverPoint b p) :=
  ((affineComplexPoints.continuous_eval (parameterFunction b p)).prodMk
    (affineComplexPoints.continuous_eval (AdjoinRoot.root (q b p)))).subtype_mk _

private theorem continuous_polynomialEvaluation (b : CoverType) (p : IncidenceIndex → ℂ) (f : (R b p)[X]) :
    Continuous (fun x : unbranchedCover b p =>
      f.eval₂ (baseEval b p (unbranchedProjection b p x)).toRingHom x.val.2) := by
  let e (x : unbranchedCover b p) : affineComplexPoints (R b p) := baseEval b p (unbranchedProjection b p x)
  have he : Continuous e := (continuous_baseEval b p).comp (continuous_unbranchedProjection b p)
  have hy : Continuous (fun x : unbranchedCover b p => x.val.2) := continuous_subtype_val.snd
  change Continuous (fun x : unbranchedCover b p => f.eval₂ (e x).toRingHom x.val.2)
  induction f using Polynomial.induction_on' with
  | add f₀ f₁ h₀ h₁ =>
    apply (h₀.add h₁).congr
    intro x
    exact (eval₂_add (e x).toRingHom x.val.2).symm
  | monomial n r =>
    apply (((affineComplexPoints.continuous_eval r).comp he).mul (hy.pow n)).congr
    intro x
    exact (eval₂_monomial (e x).toRingHom x.val.2 (n := n) (r := r)).symm

private theorem continuous_coverEval (b : CoverType) (p : IncidenceIndex → ℂ) : Continuous (coverEval b p) := by
  apply (affineComplexPoints.continuous_iff (coverEval b p)).mpr
  intro a
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective (g := q b p) a
  apply (continuous_polynomialEvaluation b p f).congr
  intro x
  exact (AdjoinRoot.liftAlgHom_mk (q b p) (baseEval b p (unbranchedProjection b p x)) x.val.2
    (coverEval_equation b p x) f).symm

/-- Evaluation at the two specified generators gives the same affine
equation as the cover used to define the periods. -/
def unbranchedCoverAffineHomeomorph (b : CoverType) (p : IncidenceIndex → ℂ) :
    affineComplexPoints (A b p) ≃ₜ unbranchedCover b p where
  toFun := coverPoint b p
  invFun := coverEval b p
  left_inv := coverEval_coverPoint b p
  right_inv := coverPoint_coverEval b p
  continuous_toFun := continuous_coverPoint b p
  continuous_invFun := continuous_coverEval b p

/-- The two affine coordinates are the values of the base parameter
and the specified covering generator. -/
theorem unbranchedCoverAffineHomeomorph_coordinates (b : CoverType) (p : IncidenceIndex → ℂ)
    (x : affineComplexPoints (A b p)) :
    (unbranchedCoverAffineHomeomorph b p x).val =
      (x (AdjoinRoot.of (q b p) (algebraMap ℂ[X] (R b p) X)), x (AdjoinRoot.root (q b p))) := rfl

private theorem baseEval_eq_ratEval (b : CoverType) (p : IncidenceIndex → ℂ)
    (t : unbranchedBase p) (a : R b p) :
    baseEval b p t a =
      (IsLocalization.Away.sec (g b p) a).1.eval t.val /
        (g b p).eval t.val ^ (IsLocalization.Away.sec (g b p) a).2 := by
  apply (eq_div_iff (pow_ne_zero _
    (unbranched_coverEvaluation_ne_zero b p t.val t.property))).mpr
  have h := congrArg (baseEval b p t) (IsLocalization.Away.sec_spec (g b p) a)
  simpa only [map_mul, map_pow, baseEval_algebraMap] using h

/-- Evaluation at a sheet point, extended by its centre outside the disk. -/
def diskAffineEval {b : CoverType} {p : IncidenceIndex → ℂ}
    (D : UnbranchedAnalyticDisk b p) (t : ℂ) : affineComplexPoints (A b p) := by
  classical
  exact if h : t ∈ Metric.ball D.center D.radius then coverEval b p (D.point t h)
    else coverEval b p (D.point D.center (Metric.mem_ball_self D.radius_pos))

private theorem diskAffineEval_algebraMap {b : CoverType} {p : IncidenceIndex → ℂ}
    (D : UnbranchedAnalyticDisk b p) (a : R b p) {t : ℂ}
    (ht : t ∈ Metric.ball D.center D.radius) :
    diskAffineEval D t (AdjoinRoot.of (q b p) a) =
      (IsLocalization.Away.sec (g b p) a).1.eval t /
        (g b p).eval t ^ (IsLocalization.Away.sec (g b p) a).2 := by
  rw [diskAffineEval, dite_eq_left ht, coverEval, AdjoinRoot.liftAlgHom_of]
  exact baseEval_eq_ratEval b p (unbranchedProjection b p (D.point t ht)) a

/-- Every regular coordinate evaluated along an actual analytic sheet is
locally analytic in the base parameter. This includes the inverses used in
the affine localization. -/
theorem unbranchedDiskAffineEval_analyticAt {b : CoverType} {p : IncidenceIndex → ℂ}
    (D : UnbranchedAnalyticDisk b p) (a : A b p) {t : ℂ}
    (ht : t ∈ Metric.ball D.center D.radius) :
    AnalyticAt ℂ (fun z => diskAffineEval D z a) t := by
  have hg := (polynomial_eval_analyticAt (g b p) t)
  have hne := unbranched_coverEvaluation_ne_zero b p t (D.avoids_branches t ht)
  have hR (r : R b p) : AnalyticAt ℂ
      (fun z => diskAffineEval D z (AdjoinRoot.of (q b p) r)) t := by
    apply ((polynomial_eval_analyticAt (IsLocalization.Away.sec (g b p) r).1 t).div
      (hg.pow _) (pow_ne_zero _ hne)).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with z hz
    exact (diskAffineEval_algebraMap D r hz).symm
  have hY : AnalyticAt ℂ (fun z => diskAffineEval D z (AdjoinRoot.root (q b p))) t := by
    apply (D.root_analytic t ht).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with z hz
    rw [diskAffineEval, dite_eq_left hz, coverEval, AdjoinRoot.liftAlgHom_root]
    rfl
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective (g := q b p) a
  induction f using Polynomial.induction_on' with
  | add f h hf hh =>
    apply (hf.add hh).congr
    exact Filter.Eventually.of_forall (fun z => by simp [Pi.add_apply])
  | monomial n r =>
    have h := (hR r).mul (hY.pow n)
    apply h.congr
    exact Filter.Eventually.of_forall (fun z => by
      simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
        AdjoinRoot.root, Pi.mul_apply, Pi.pow_apply])

theorem diskAffineEval_eq_homeomorph_symm {b : CoverType} {p : IncidenceIndex → ℂ}
    (D : UnbranchedAnalyticDisk b p) {t : ℂ} (ht : t ∈ Metric.ball D.center D.radius) :
    diskAffineEval D t = (unbranchedCoverAffineHomeomorph b p).symm (D.point t ht) := by
  rw [diskAffineEval, dite_eq_left ht]
  rfl

/-- The ordinary complex-point space of the unbranched affine scheme
is the same topological cover used for the path integrals. -/
def unbranchedCoverSchemeHomeomorph (b : CoverType) (p : IncidenceIndex → ℂ) :
    schemeComplexPoints (affineSchemeOver ℂ (A b p)) ≃ₜ unbranchedCover b p :=
  (affineSchemePointHomeomorph (A b p)).symm.trans (unbranchedCoverAffineHomeomorph b p)

/-- The actual native affine scheme of the punctured parameter line. -/
def unbranchedBaseSchemeHomeomorph (b : CoverType) (p : IncidenceIndex → ℂ) :
    schemeComplexPoints (affineSchemeOver ℂ (R b p)) ≃ₜ unbranchedBase p :=
  (affineSchemePointHomeomorph (R b p)).symm.trans (unbranchedBaseAffineHomeomorph b p)

/-- The affine cover's morphism to its localized base is the original
projection used by the period integrals. -/
theorem unbranchedCoverSchemeHomeomorph_projection (b : CoverType) (p : IncidenceIndex → ℂ)
    (x : schemeComplexPoints (affineSchemeOver ℂ (A b p))) :
    let e := affineAlgHomOverSpecEquiv ℂ (R b p) (A b p) (AdjoinRoot.ofAlgHom ℂ (q b p))
    unbranchedBaseSchemeHomeomorph b p (schemeComplexPoints.map e x) =
      unbranchedProjection b p (unbranchedCoverSchemeHomeomorph b p x) := by
  let g := AdjoinRoot.ofAlgHom ℂ (q b p)
  let e := affineAlgHomOverSpecEquiv ℂ (R b p) (A b p) g
  let F := affineSchemePointEquiv (A b p)
  let G := affineSchemePointEquiv (R b p)
  let z := F.symm x
  have h := affineSchemePointEquiv_comap g z
  change G (z.comp g) = F z ≫ e at h
  rw [F.apply_symm_apply x] at h
  change unbranchedBaseAffineHomeomorph b p (G.symm (schemeComplexPoints.map e x)) =
    unbranchedProjection b p (unbranchedCoverAffineHomeomorph b p z)
  rw [show schemeComplexPoints.map e x = G (z.comp g) from h.symm, Equiv.symm_apply_apply]
  apply Subtype.ext
  rfl

#print axioms unbranchedCoverAffineHomeomorph
#print axioms unbranchedCoverSchemeHomeomorph
#print axioms unbranchedCoverSchemeHomeomorph_projection

end

end Mumford.CyclicPeriodField
