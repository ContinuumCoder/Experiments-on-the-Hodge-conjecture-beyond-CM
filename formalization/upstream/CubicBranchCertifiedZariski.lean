import Mumford.PolynomialQuotientsOn
import MumfordUpstream.CubicBranchTwoSectionsOpen

/-! The Newton-certified locus itself is principal open on the distinct
eight-point parameter space. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.PolynomialQuotientsOn

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev DistinctBranch := {t : CubicBranchParameter // Function.Injective t.points}
private abbrev BranchPolynomial := MvPolynomial CubicBranchParameterIndex ℂ

private theorem coordinate_isQuotient {X : Type*} (a : X → CubicBranchParameter) (i : CubicBranchParameterIndex) :
    IsPolynomialQuotient a (fun x => a x i) := by
  simpa only [eval_X] using IsPolynomialQuotient.polynomial (a := a) (MvPolynomial.X i)

private theorem branch_row_isQuotient (i j : Fin 4) :
    IsPolynomialQuotient (Subtype.val : DistinctBranch → CubicBranchParameter)
      (fun t => t.val.rows.entries i j) := by
  simp only [CubicBranchParameter.rows,branchPlaneRows_eq_withInverses,branchRowsWithInverses]
  apply IsPolynomialQuotient.finsetProd
  intro k hk
  have hq (i : IncidenceIndex) :
      IsPolynomialQuotient (Subtype.val : DistinctBranch → CubicBranchParameter) (fun t => t.val.points i) :=
    coordinate_isQuotient Subtype.val (.inl i)
  refine ((hq (.inl j)).sub (hq (.inl k)) |>.inv ?_).mul ((hq (.inr i)).sub (hq (.inl k)))
  intro t
  exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hk) (Sum.inl_injective (t.property h)).symm)

private theorem chart_pivots (t : DistinctBranch) :
    t.val.rows.entries 0 2 ≠ 0 ∧ t.val.rows.entries 1 2 ≠ 0 ∧
      (coefficients t.val.rows t.val.gamma).a5Base ≠ 0 :=
  branchPlaneRows_chart_pivots t.val.points t.property t.val.gamma

def branchPivotEval (t : DistinctBranch) : ConfigurationChart →+* ℂ :=
  configurationEvaluation t.val.rows t.val.gamma (chart_pivots t).1 (chart_pivots t).2.1

private theorem branchPivotEval_isQuotient (b : ConfigurationChart) :
    IsPolynomialQuotient (Subtype.val : DistinctBranch → CubicBranchParameter)
      (fun t => branchPivotEval t b) := by
  apply localizedEvaluation (Submonoid.powers pivotProduct) branchPivotEval _ b
  intro p
  let w (t : DistinctBranch) : PlaneParameter → ℂ :=
    Sum.elim (fun ij => t.val.rows.entries ij.1 ij.2) (fun _ => t.val.gamma)
  have he (t : DistinctBranch) : branchPivotEval t (algebraMap ConfigurationRing ConfigurationChart p) =
      eval₂Hom (Rat.castHom ℂ) (w t) p := by
    rw [branchPivotEval,configurationEvaluation,IsLocalization.Away.lift_eq]
    rfl
  simp_rw [he]
  clear he
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval₂Hom_C] using IsPolynomialQuotient.const (a := Subtype.val) (Rat.castHom ℂ c)
  | add a b ha hb =>
    have h : (fun t : DistinctBranch => eval₂Hom (Rat.castHom ℂ) (w t) (a+b)) =
        (fun t : DistinctBranch => eval₂Hom (Rat.castHom ℂ) (w t) a + eval₂Hom (Rat.castHom ℂ) (w t) b) :=
      funext (fun t => (eval₂Hom (Rat.castHom ℂ) (w t)).map_add a b)
    rw [h]
    exact ha.add hb
  | mul_X a i ha =>
    have hi : IsPolynomialQuotient (Subtype.val : DistinctBranch → CubicBranchParameter) (fun t => w t i) := by
      cases i with
      | inl j => exact branch_row_isQuotient j.1 j.2
      | inr _ => exact coordinate_isQuotient Subtype.val (.inr ())
    have he (t : DistinctBranch) : eval₂Hom (Rat.castHom ℂ) (w t) (X i) = w t i := by simp
    have hm (t : DistinctBranch) :
        eval₂Hom (Rat.castHom ℂ) (w t) (a * X i) = eval₂Hom (Rat.castHom ℂ) (w t) a * w t i := by
      rw [(eval₂Hom (Rat.castHom ℂ) (w t)).map_mul,he]
    have h : (fun t : DistinctBranch => eval₂Hom (Rat.castHom ℂ) (w t) (a * X i)) =
        (fun t : DistinctBranch => eval₂Hom (Rat.castHom ℂ) (w t) a * w t i) :=
      funext hm
    rw [h]
    exact ha.mul hi

theorem branchConfigurationEvaluation_isPolynomialQuotient {X : Type*}
    (a : X → CubicBranchParameter) (ha : ∀ x, Function.Injective (a x).points)
    (b : ConfigurationChart) : IsPolynomialQuotient a
      (fun x => branchPivotEval ⟨a x,ha x⟩ b) :=
  (branchPivotEval_isQuotient b).comp (fun x => ⟨a x,ha x⟩)

theorem branchConfigurationEvaluation_coefficients (t : CubicBranchParameter)
    (h : Function.Injective t.points) :
    universalCubicCoefficients.map (branchPivotEval ⟨t,h⟩) = coefficients t.rows t.gamma :=
  universalCubicCoefficients_specialize _ _ _ _

private def branchRootEval (t : DistinctBranch) : SecondSectionChart →+* ℂ :=
  sectionChartEvaluation t.val.rows t.val.gamma (chart_pivots t).1 (chart_pivots t).2.1 (chart_pivots t).2.2

private theorem branchRootEval_isQuotient (b : SecondSectionChart) :
    IsPolynomialQuotient (Subtype.val : DistinctBranch → CubicBranchParameter)
      (fun t => branchRootEval t b) := by
  apply localizedEvaluation (Submonoid.powers universalCubicCoefficients.a5Base) branchRootEval _ b
  intro a
  have he (t : DistinctBranch) :
      branchRootEval t (algebraMap ConfigurationChart SecondSectionChart a) = branchPivotEval t a :=
    sectionChartEvaluation_algebraMap t.val.rows t.val.gamma (chart_pivots t).1 (chart_pivots t).2.1 (chart_pivots t).2.2 a
  simpa only [he] using branchPivotEval_isQuotient a

private abbrev WithFrame := {t : DistinctBranch // branchRootEval t sectionFrameDeterminant ≠ 0}
private def branchOfFrame (t : WithFrame) : CubicBranchParameter := t.val.val

private def branchFrameEval (t : WithFrame) : FrameChart →+* ℂ :=
  frameChartEvaluation (branchRootEval t.val) t.property

private theorem branchFrameEval_isQuotient (b : FrameChart) :
    IsPolynomialQuotient branchOfFrame (fun t => branchFrameEval t b) := by
  apply localizedEvaluation (Submonoid.powers sectionFrameDeterminant) branchFrameEval _ b
  intro a
  have he (t : WithFrame) :
      branchFrameEval t (algebraMap SecondSectionChart FrameChart a) = branchRootEval t.val a :=
    frameChartEvaluation_map (branchRootEval t.val) t.property a
  have h := (branchRootEval_isQuotient a).comp (Subtype.val : WithFrame → DistinctBranch)
  change IsPolynomialQuotient branchOfFrame (fun x => branchRootEval x.val a) at h
  simpa only [he] using h

/-- One polynomial detects the distinct and Newton-certified locus on the
affine space of the eight branch locations and the cubic parameter. -/
theorem exists_polynomial_detecting_branchNewtonCertification :
    ∃ f : BranchPolynomial, ∀ t : CubicBranchParameter, eval t f ≠ 0 ↔
      Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters := by
  obtain ⟨d,hd⟩ := (branchRootEval_isQuotient sectionFrameDeterminant).nonzero_iff_polynomial
  obtain ⟨c,hc⟩ := (branchFrameEval_isQuotient configurationNewtonFaces.certificate).nonzero_iff_polynomial
  refine ⟨(distinctBranchPolynomial*d)*c,fun t => ?_⟩
  simp only [map_mul,mul_ne_zero_iff,eval_distinctBranchPolynomial_ne_zero_iff]
  constructor
  · rintro ⟨⟨hp,hD⟩,hC⟩
    let p : DistinctBranch := ⟨t,hp⟩
    let q : WithFrame := ⟨p,(hd p).mpr hD⟩
    refine ⟨hp,(chart_pivots p).1,(chart_pivots p).2.1,(chart_pivots p).2.2,q.property,?_⟩
    rw [NewtonFaceFamily.fieldPoint_mem_principalOpen, ← NewtonFaceFamily.map_certificate]
    exact (hc q).mpr hC
  · rintro ⟨hp,h₀,h₁,hA,hdet,hOpen⟩
    let p : DistinctBranch := ⟨t,hp⟩
    let q : WithFrame := ⟨p,hdet⟩
    rw [NewtonFaceFamily.fieldPoint_mem_principalOpen, ← NewtonFaceFamily.map_certificate] at hOpen
    exact ⟨⟨hp,(hd p).mp hdet⟩,(hc q).mp hOpen⟩

/-- One nonempty absolute principal open gives both the exact two-section
projective Jacobian locus and the Newton certificate at every parameter. -/
theorem exists_absolute_branchTwoSection_Newton_principalOpen :
    ∃ f : BranchPolynomial, f ≠ 0 ∧ ∀ t : CubicBranchParameter, eval t f ≠ 0 →
      Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
      cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
        Set.range (movingSectionAmbientPoint t.rows t.gamma) := by
  obtain ⟨d,_,⟨t,hCert,ht⟩,hJ⟩ := exists_absolute_branchTwoSection_principalOpen
  obtain ⟨c,hc⟩ := exists_polynomial_detecting_branchNewtonCertification
  have hn := mul_ne_zero ht ((hc t).mpr ⟨(hJ t ht).1,hCert⟩)
  refine ⟨d*c,fun h => hn (by rw [← map_mul,h,map_zero]),fun t ht => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at ht
  exact ⟨(hJ t ht.1).1,((hc t).mp ht.2).2,(hJ t ht.1).2⟩

/-- Evaluation of any framed chart coefficient is a quotient of polynomials
in the ordered branch locations, everywhere on the chart in question. -/
theorem framedConfigurationPoint_isPolynomialQuotient
    {X : Type*} (a : X → CubicBranchParameter) (ha : ∀ x, Function.Injective (a x).points)
    (h₀ : ∀ x, (a x).rows.entries 0 2 ≠ 0)
    (h₁ : ∀ x, (a x).rows.entries 1 2 ≠ 0)
    (hA : ∀ x, (coefficients (a x).rows (a x).gamma).a5Base ≠ 0)
    (hdet : ∀ x, sectionChartEvaluation (a x).rows (a x).gamma (h₀ x) (h₁ x) (hA x)
      sectionFrameDeterminant ≠ 0)
    (b : FrameChart) :
    IsPolynomialQuotient a (fun x => framedConfigurationPoint (a x).rows (a x).gamma
      (h₀ x) (h₁ x) (hA x) (hdet x) b) := by
  let e (x : X) : WithFrame := ⟨⟨a x,ha x⟩,hdet x⟩
  exact (branchFrameEval_isQuotient b).comp e

#print axioms framedConfigurationPoint_isPolynomialQuotient
#print axioms exists_polynomial_detecting_branchNewtonCertification
#print axioms exists_absolute_branchTwoSection_Newton_principalOpen

end

end MumfordUpstream.CubicAmbientTopology
