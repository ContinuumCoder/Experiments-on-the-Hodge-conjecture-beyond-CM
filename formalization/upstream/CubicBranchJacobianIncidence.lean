import Mumford.ConstructiblePolynomialIncidence
import Mumford.CubicBranchPolynomialParameters
import Mumford.CubicPolynomialSectionCuts
import MumfordUpstream.CubicSingleChartJacobian
import MumfordUpstream.CubicSectionIncidence

/-! The extra projective Jacobian points are a finite union of polynomial
incidences over the original eight-branch-point and cubic-parameter space. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial PrimeSpectrum Topology
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.CubicDivisorTransition (CubicCoefficients)
open Mumford.ConstructibleAnalyticAvoidance
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

abbrev CubicBranchParameterIndex := IncidenceIndex ⊕ Unit
abbrev CubicBranchParameter := CubicBranchParameterIndex → ℂ

def CubicBranchParameter.points (t : CubicBranchParameter) : IncidenceIndex → ℂ := t ∘ Sum.inl
def CubicBranchParameter.gamma (t : CubicBranchParameter) : ℂ := t (.inr ())
def CubicBranchParameter.rows (t : CubicBranchParameter) : PlaneRows ℂ := branchPlaneRows t.points

private abbrev BranchScalars := (Fin 4 × Fin 4) ⊕ Fin 3
private abbrev BranchAux := Fin 6 ⊕ BranchScalars
private abbrev BranchCoeffRing := MvPolynomial (BranchScalars ⊕ CubicBranchParameterIndex) ℂ
private abbrev BranchIncidenceRing := MvPolynomial (BranchAux ⊕ CubicBranchParameterIndex) ℂ
private abbrev BranchEquations := Option (Fin 6) ⊕ ((Fin 4 × Fin 4) ⊕ Fin 4)

private def liftCoefficient : BranchCoeffRing →+* BranchIncidenceRing :=
  (rename (Sum.map Sum.inr id)).toRingHom

private def homogeneousVariable (i : Fin 6) : BranchIncidenceRing := X (.inl (.inl i))

private def flatten : MvPolynomial (Fin 6) BranchCoeffRing →+* BranchIncidenceRing :=
  eval₂Hom liftCoefficient homogeneousVariable

private def branchVariable (i : IncidenceIndex) : BranchCoeffRing := X (.inr (.inl i))
private def gammaVariable : BranchCoeffRing := X (.inr (.inr ()))
private def differenceInverse (i j : Fin 4) : BranchCoeffRing := X (.inl (.inl (i,j)))
private def scalarVariable (i : Fin 3) : BranchCoeffRing := X (.inl (.inr i))

private def branchRowPolynomial : Fin 4 → Fin 4 → BranchCoeffRing :=
  branchRowsWithInverses branchVariable differenceInverse

private def branchCoefficientPolynomial : CubicCoefficients BranchCoeffRing :=
  coefficientsWithInverses branchRowPolynomial (scalarVariable 0) (scalarVariable 1) gammaVariable

private def polynomialEquation (a : AmbientChartIndex) : BranchEquations → BranchIncidenceRing
  | .inl i => flatten (i.elim (cubicPolynomialOver branchCoefficientPolynomial a.1)
      (fun j => pderiv j (cubicPolynomialOver branchCoefficientPolynomial a.1)))
  | .inr (.inl (j,k)) => liftCoefficient (if j = k then 0 else
      differenceInverse j k * (branchVariable (.inl j) - branchVariable (.inl k)) - 1)
  | .inr (.inr i) => ![
      liftCoefficient (scalarVariable 0 * branchRowPolynomial 0 2 - 1),
      liftCoefficient (scalarVariable 1 * branchRowPolynomial 1 2 - 1),
      liftCoefficient (branchCoefficientPolynomial.a5Base * scalarVariable 2 + branchCoefficientPolynomial.a5),
      homogeneousVariable a.2.succ - 1] i

private def polynomialInequation (a : AmbientChartIndex) (j k : Option (Fin 5)) : BranchIncidenceRing :=
  sectionCut a.1 (liftCoefficient (scalarVariable 2)) 0 homogeneousVariable j *
    sectionCut a.1 (liftCoefficient (scalarVariable 2)) 1 homogeneousVariable k

private def scalarTuple (t : CubicBranchParameter) : BranchScalars → ℂ :=
  Sum.elim (fun jk => (t.points (.inl jk.1) - t.points (.inl jk.2))⁻¹)
    ![(t.rows.entries 0 2)⁻¹,(t.rows.entries 1 2)⁻¹,framedSecondSectionRoot t.rows t.gamma]

private def evalScalars (t : CubicBranchParameter) (s : BranchScalars → ℂ) : BranchCoeffRing →+* ℂ :=
  eval (Sum.elim s t)

private def evalIncidence (t : CubicBranchParameter) (v : Fin 6 → ℂ) (s : BranchScalars → ℂ) :
    BranchIncidenceRing →+* ℂ := eval (Sum.elim (Sum.elim v s) t)

private theorem evalIncidence_liftCoefficient (t : CubicBranchParameter) (v : Fin 6 → ℂ)
    (s : BranchScalars → ℂ) (f : BranchCoeffRing) :
    evalIncidence t v s (liftCoefficient f) = evalScalars t s f := by
  change eval (Sum.elim (Sum.elim v s) t) (rename (Sum.map Sum.inr id) f) = eval (Sum.elim s t) f
  rw [eval_rename]
  have he : Sum.elim (Sum.elim v s) t ∘ Sum.map Sum.inr id = Sum.elim s t := by
    funext i
    cases i <;> rfl
  rw [he]

private theorem evalIncidence_flatten (t : CubicBranchParameter) (v : Fin 6 → ℂ)
    (s : BranchScalars → ℂ) (F : MvPolynomial (Fin 6) BranchCoeffRing) :
    evalIncidence t v s (flatten F) = eval v (F.map (evalScalars t s)) := by
  have he : (evalIncidence t v s).comp flatten =
      (eval v).comp (MvPolynomial.map (evalScalars t s)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change evalIncidence t v s (eval₂Hom liftCoefficient homogeneousVariable (C r)) = _
      rw [eval₂Hom_C, evalIncidence_liftCoefficient]
      simp
    · intro i
      simp only [RingHom.comp_apply, flatten, map_X, eval_X]
      simp [evalIncidence, homogeneousVariable]
  exact RingHom.congr_fun he F

@[simp] private theorem evalScalars_branchVariable (t : CubicBranchParameter) (s : BranchScalars → ℂ)
    (i : IncidenceIndex) : evalScalars t s (branchVariable i) = t.points i := by
  simp [evalScalars, branchVariable, CubicBranchParameter.points]

@[simp] private theorem evalScalars_gammaVariable (t : CubicBranchParameter) (s : BranchScalars → ℂ) :
    evalScalars t s gammaVariable = t.gamma := by simp [evalScalars, gammaVariable, CubicBranchParameter.gamma]

@[simp] private theorem evalScalars_differenceInverse (t : CubicBranchParameter) (s : BranchScalars → ℂ)
    (j k : Fin 4) : evalScalars t s (differenceInverse j k) = s (.inl (j,k)) := by
  simp [evalScalars,differenceInverse]

@[simp] private theorem evalScalars_scalarVariable (t : CubicBranchParameter) (s : BranchScalars → ℂ)
    (i : Fin 3) : evalScalars t s (scalarVariable i) = s (.inr i) := by
  simp [evalScalars,scalarVariable]

@[simp] private theorem evalIncidence_homogeneousVariable (t : CubicBranchParameter) (v : Fin 6 → ℂ)
    (s : BranchScalars → ℂ) (i : Fin 6) : evalIncidence t v s (homogeneousVariable i) = v i := by
  simp [evalIncidence,homogeneousVariable]

private theorem evalScalars_branchRowPolynomial (t : CubicBranchParameter) (s : BranchScalars → ℂ)
    (h : ∀ j k, j ≠ k → s (.inl (j,k)) = (t.points (.inl j) - t.points (.inl k))⁻¹)
    (i j : Fin 4) : evalScalars t s (branchRowPolynomial i j) = t.rows.entries i j := by
  rw [branchRowPolynomial, branchRowsWithInverses_map,
    show t.rows.entries i j = (branchPlaneRows t.points).entries i j from rfl,
    branchPlaneRows_eq_withInverses]
  unfold branchRowsWithInverses
  apply Finset.prod_congr rfl
  intro k hk
  simp only [Function.comp_apply, evalScalars_differenceInverse, evalScalars_branchVariable]
  rw [h j k (Finset.ne_of_mem_erase hk).symm]

private theorem evalScalars_branchCoefficientPolynomial (t : CubicBranchParameter) (s : BranchScalars → ℂ)
    (h : ∀ j k, j ≠ k → s (.inl (j,k)) = (t.points (.inl j) - t.points (.inl k))⁻¹)
    (h₀ : s (.inr 0) = (t.rows.entries 0 2)⁻¹)
    (h₁ : s (.inr 1) = (t.rows.entries 1 2)⁻¹) :
    branchCoefficientPolynomial.map (evalScalars t s) = coefficients t.rows t.gamma := by
  rw [branchCoefficientPolynomial, coefficientsWithInverses_map]
  simp only [evalScalars_scalarVariable, evalScalars_gammaVariable,h₀,h₁,
    evalScalars_branchRowPolynomial t s h]
  exact coefficientsWithInverses_eq t.rows t.gamma

theorem chart_section_eq_iff_cuts (root : ℂ) (a : AmbientChartIndex) (u : ProjectivePatchIndex a.2 → ℂ)
    (j : Fin 2) :
    projectivePatchMap a.1 a.2 u = finiteAmbientInclusion
      (sectionBase root j, Projectivization.mk' ℂ (sectionFibre j)) ↔
      ∀ i, sectionCut a.1 root j (dehomogenizedLift a.2 u) i = 0 := by
  have h₀ : dehomogenizedLift a.2 u 0 = u (baseCoord a.2) := by
    simp [dehomogenizedLift, (baseCoord a.2).property]
  have hs : ∀ i : Fin 5, dehomogenizedLift a.2 u i.succ = (fibreNormalized a.2 u).val i := fun _ => rfl
  have h₁ : dehomogenizedLift a.2 u 1 = (fibreNormalized a.2 u).val 0 := rfl
  rcases a with ⟨b,p⟩
  cases b
  · rw [projectivePatchMap,show chartInclusion false = finiteAmbientInclusion from rfl,
      finiteAmbientInclusion_eq_section_iff]
    constructor
    · rintro ⟨h,hv⟩ (i | i)
      · simpa [sectionCut,h₀,sectionBase,sub_eq_zero] using h
      · simpa [sectionCut,hs,h₁,sectionFibre,sub_eq_zero] using hv i
    · intro h
      exact ⟨by simpa [sectionCut,h₀,sectionBase,sub_eq_zero] using h none,
        fun i => by simpa [sectionCut,hs,h₁,sectionFibre,sub_eq_zero] using h (some i)⟩
  · rw [projectivePatchMap,show chartInclusion true = infinityAmbientInclusion from rfl,
      infinityAmbientInclusion_eq_section_iff]
    have h : (fun i : Fin 5 =>
        ![sectionBase root j * (sectionFibre j).val 0,(sectionFibre j).val 1,(sectionFibre j).val 2,
          sectionBase root j * (sectionFibre j).val 3,0] i) = fibreChange (sectionBase root j) (sectionFibre j).val := by
      funext i
      fin_cases i <;> fin_cases j <;> simp [sectionFibre,fibreChange]
    constructor
    · rintro ⟨hb,hv⟩ (i | i)
      · simpa [sectionCut,sectionBase,h₀,sub_eq_zero] using hb
      · have hi := congrFun h i
        have hv' := hv i
        rw [← hi] at hv'
        simpa [sectionCut,sectionBase,sectionFibre,hs,h₁,sub_eq_zero] using hv'
    · intro hc
      exact ⟨by simpa [sectionCut,sectionBase,h₀,sub_eq_zero] using hc none,
        fun i => by
          rw [← congrFun h i]
          simpa [sectionCut,sectionBase,sectionFibre,hs,h₁,sub_eq_zero] using hc (some i)⟩

private theorem evalIncidence_jacobian (t : CubicBranchParameter) (s : BranchScalars → ℂ)
    (v : Fin 6 → ℂ) (a : AmbientChartIndex)
    (h : branchCoefficientPolynomial.map (evalScalars t s) = coefficients t.rows t.gamma)
    (w : Option (Fin 6)) :
    evalIncidence t v s (polynomialEquation a (.inl w)) =
      eval v (w.elim (cubicAnalyticChartPolynomial (coefficients t.rows t.gamma) a.1)
        (fun j => pderiv j (cubicAnalyticChartPolynomial (coefficients t.rows t.gamma) a.1))) := by
  cases w with
  | none =>
    simp only [polynomialEquation, Option.elim_none, evalIncidence_flatten, cubicPolynomialOver_map, h]
    rfl
  | some j =>
    simp only [polynomialEquation, Option.elim_some, evalIncidence_flatten, ← pderiv_map,
      cubicPolynomialOver_map, h]
    rfl

private theorem evalIncidence_inequation (t : CubicBranchParameter) (s : BranchScalars → ℂ)
    (v : Fin 6 → ℂ) (a : AmbientChartIndex) (j k : Option (Fin 5)) :
    evalIncidence t v s (polynomialInequation a j k) =
      sectionCut a.1 (s (.inr 2)) 0 v j * sectionCut a.1 (s (.inr 2)) 1 v k := by
  have h : evalIncidence t v s ∘ homogeneousVariable = v := by
    funext i
    exact evalIncidence_homogeneousVariable t v s i
  simp [polynomialInequation, sectionCut_map, evalIncidence_liftCoefficient, h]

private theorem eq_inv_of_mul_eq_one {a b : ℂ} (hb : b ≠ 0) (h : a * b = 1) : a = b⁻¹ := by
  simpa only [one_div] using (eq_div_iff hb).mpr h

private theorem scalarConstraint_values (t : CubicBranchParameter) (v : Fin 6 → ℂ)
    (s : BranchScalars → ℂ) (a : AmbientChartIndex)
    (hPoints : Function.Injective (t.points ∘ Sum.inl))
    (h₀ : t.rows.entries 0 2 ≠ 0) (h₁ : t.rows.entries 1 2 ≠ 0)
    (hA : (coefficients t.rows t.gamma).a5Base ≠ 0)
    (h : ∀ i, evalIncidence t v s (polynomialEquation a (.inr i)) = 0) :
    branchCoefficientPolynomial.map (evalScalars t s) = coefficients t.rows t.gamma ∧
      s (.inr 2) = framedSecondSectionRoot t.rows t.gamma ∧ v a.2.succ = 1 := by
  have hDiff (j k : Fin 4) (hjk : j ≠ k) :
      s (.inl (j,k)) = (t.points (.inl j) - t.points (.inl k))⁻¹ := by
    have hg := h (.inl (j,k))
    have hn : t.points (.inl j) - t.points (.inl k) ≠ 0 := sub_ne_zero.mpr fun hn => hjk (hPoints hn)
    apply eq_inv_of_mul_eq_one hn
    simpa only [polynomialEquation, ite_eq_right hjk,evalIncidence_liftCoefficient,map_sub,map_mul,
      evalScalars_differenceInverse,evalScalars_branchVariable,map_one,sub_eq_zero] using hg
  have hInv₀ : s (.inr 0) = (t.rows.entries 0 2)⁻¹ := by
    apply eq_inv_of_mul_eq_one h₀
    have hg := h (.inr 0)
    change evalIncidence t v s (liftCoefficient (scalarVariable 0 * branchRowPolynomial 0 2 - 1)) = 0 at hg
    simpa only [evalIncidence_liftCoefficient,map_sub,map_mul,map_one,evalScalars_scalarVariable,
      evalScalars_branchRowPolynomial t s hDiff,sub_eq_zero] using hg
  have hInv₁ : s (.inr 1) = (t.rows.entries 1 2)⁻¹ := by
    apply eq_inv_of_mul_eq_one h₁
    have hg := h (.inr 1)
    change evalIncidence t v s (liftCoefficient (scalarVariable 1 * branchRowPolynomial 1 2 - 1)) = 0 at hg
    simpa only [evalIncidence_liftCoefficient,map_sub,map_mul,map_one,evalScalars_scalarVariable,
      evalScalars_branchRowPolynomial t s hDiff,sub_eq_zero] using hg
  have hC := evalScalars_branchCoefficientPolynomial t s hDiff hInv₀ hInv₁
  have hR : s (.inr 2) = framedSecondSectionRoot t.rows t.gamma := by
    apply (eq_div_iff hA).mpr
    have hg := h (.inr 2)
    change evalIncidence t v s (liftCoefficient
      (branchCoefficientPolynomial.a5Base * scalarVariable 2 + branchCoefficientPolynomial.a5)) = 0 at hg
    have h₀' := congrArg CubicCoefficients.a5Base hC
    have h₁' := congrArg CubicCoefficients.a5 hC
    change evalScalars t s branchCoefficientPolynomial.a5Base = _ at h₀'
    change evalScalars t s branchCoefficientPolynomial.a5 = _ at h₁'
    rw [evalIncidence_liftCoefficient,map_add,map_mul,evalScalars_scalarVariable,h₀',h₁',mul_comm] at hg
    exact eq_neg_of_add_eq_zero_left hg
  have hv := h (.inr 3)
  change evalIncidence t v s (homogeneousVariable a.2.succ - 1) = 0 at hv
  exact ⟨hC,hR,by simpa only [map_sub,map_one,evalIncidence_homogeneousVariable,sub_eq_zero] using hv⟩

private theorem scalarTuple_satisfies_constraints (t : CubicBranchParameter)
    (v : Fin 6 → ℂ) (a : AmbientChartIndex) (hv : v a.2.succ = 1)
    (hPoints : Function.Injective (t.points ∘ Sum.inl))
    (h₀ : t.rows.entries 0 2 ≠ 0) (h₁ : t.rows.entries 1 2 ≠ 0)
    (hA : (coefficients t.rows t.gamma).a5Base ≠ 0) :
    branchCoefficientPolynomial.map (evalScalars t (scalarTuple t)) = coefficients t.rows t.gamma ∧
      ∀ i, evalIncidence t v (scalarTuple t) (polynomialEquation a (.inr i)) = 0 := by
  have hC := evalScalars_branchCoefficientPolynomial t (scalarTuple t) (fun _ _ _ => rfl) rfl rfl
  have h₀' := congrArg CubicCoefficients.a5Base hC
  have h₁' := congrArg CubicCoefficients.a5 hC
  change evalScalars t (scalarTuple t) branchCoefficientPolynomial.a5Base = _ at h₀'
  change evalScalars t (scalarTuple t) branchCoefficientPolynomial.a5 = _ at h₁'
  refine ⟨hC,?_⟩
  rintro (⟨j,k⟩ | i)
  · by_cases he : j = k
    · simp [polynomialEquation, he]
    · have hn : t.points (.inl j) - t.points (.inl k) ≠ 0 := sub_ne_zero.mpr fun hn => he (hPoints hn)
      simp only [polynomialEquation, ite_eq_right he,evalIncidence_liftCoefficient,map_sub,map_mul,
        evalScalars_differenceInverse,evalScalars_branchVariable,map_one,sub_eq_zero]
      exact inv_mul_cancel₀ hn
  · fin_cases i
    · change evalIncidence t v (scalarTuple t) (liftCoefficient
        (scalarVariable 0 * branchRowPolynomial 0 2 - 1)) = 0
      simp only [evalIncidence_liftCoefficient,map_sub,map_mul,map_one,evalScalars_scalarVariable,
        evalScalars_branchRowPolynomial t (scalarTuple t) (fun _ _ _ => rfl),sub_eq_zero]
      exact inv_mul_cancel₀ h₀
    · change evalIncidence t v (scalarTuple t) (liftCoefficient
        (scalarVariable 1 * branchRowPolynomial 1 2 - 1)) = 0
      simp only [evalIncidence_liftCoefficient,map_sub,map_mul,map_one,evalScalars_scalarVariable,
        evalScalars_branchRowPolynomial t (scalarTuple t) (fun _ _ _ => rfl),sub_eq_zero]
      exact inv_mul_cancel₀ h₁
    · change evalIncidence t v (scalarTuple t) (liftCoefficient
        (branchCoefficientPolynomial.a5Base * scalarVariable 2 + branchCoefficientPolynomial.a5)) = 0
      rw [evalIncidence_liftCoefficient,map_add,map_mul,evalScalars_scalarVariable,h₀',h₁']
      change (coefficients t.rows t.gamma).a5Base *
        (-(coefficients t.rows t.gamma).a5 / (coefficients t.rows t.gamma).a5Base) +
        (coefficients t.rows t.gamma).a5 = 0
      rw [mul_comm, div_mul_cancel₀ _ hA, neg_add_cancel]
    · change evalIncidence t v (scalarTuple t) (homogeneousVariable a.2.succ - 1) = 0
      simp only [map_sub,map_one,evalIncidence_homogeneousVariable,hv,sub_self]

private abbrev equationLabels := Fintype.equivFin BranchEquations

private def projectedIncidence (a : AmbientChartIndex) (j k : Option (Fin 5)) :
    Set (PrimeSpectrum (MvPolynomial CubicBranchParameterIndex ℂ)) :=
  PrimeSpectrum.comap parameterInclusion '' (PolynomialIncidence
    (polynomialInequation a j k) (polynomialEquation a ∘ equationLabels.symm)).toSet

/-- The union over all candidate charts and nonzero section minors. -/
def branchExtraJacobianIncidence : Set (PrimeSpectrum (MvPolynomial CubicBranchParameterIndex ℂ)) :=
  ⋃ a, ⋃ j, ⋃ k, projectedIncidence a j k

theorem isConstructible_branchExtraJacobianIncidence : IsConstructible branchExtraJacobianIncidence := by
  apply IsConstructible.iUnion
  intro a
  apply IsConstructible.iUnion
  intro j
  apply IsConstructible.iUnion
  intro k
  exact isConstructible_projectedPolynomialIncidence _ _

private theorem affinePoint_mem_projectedIncidence_iff (t : CubicBranchParameter) (a : AmbientChartIndex)
    (j k : Option (Fin 5)) : affinePoint t ∈ projectedIncidence a j k ↔
      ∃ (v : Fin 6 → ℂ) (s : BranchScalars → ℂ),
        (∀ i, evalIncidence t v s (polynomialEquation a i) = 0) ∧
          evalIncidence t v s (polynomialInequation a j k) ≠ 0 := by
  rw [projectedIncidence, affinePoint_mem_projectedPolynomialIncidence_iff]
  constructor
  · rintro ⟨y,hy,hn⟩
    let v := y ∘ Sum.inl
    let s := y ∘ Sum.inr
    have hs : Sum.elim v s = y := by funext i; cases i <;> rfl
    refine ⟨v,s,fun i => ?_,?_⟩
    · have hh := hy (equationLabels i)
      simpa only [evalIncidence,hs,Function.comp_apply,Equiv.symm_apply_apply] using hh
    · simpa only [evalIncidence,hs] using hn
  · rintro ⟨v,s,h,hn⟩
    exact ⟨Sum.elim v s,fun i => h (equationLabels.symm i),hn⟩

/-- On the branch and pivot chart, the projected polynomial incidence on
complex points is exactly the presence of an additional projective
Jacobian point of the actual cubic. -/
theorem affinePoint_mem_branchExtraJacobianIncidence_iff (t : CubicBranchParameter)
    (hPoints : Function.Injective (t.points ∘ Sum.inl))
    (h₀ : t.rows.entries 0 2 ≠ 0) (h₁ : t.rows.entries 1 2 ≠ 0)
    (hA : (coefficients t.rows t.gamma).a5Base ≠ 0) :
    affinePoint t ∈ branchExtraJacobianIncidence ↔
      ¬ cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) ⊆
        range (movingSectionAmbientPoint t.rows t.gamma) := by
  let A := coefficients t.rows t.gamma
  let r := framedSecondSectionRoot t.rows t.gamma
  constructor
  · intro ht hsub
    simp only [branchExtraJacobianIncidence, mem_iUnion] at ht
    obtain ⟨a,j,k,hcert⟩ := ht
    obtain ⟨v,s,heq,hn⟩ := (affinePoint_mem_projectedIncidence_iff t a j k).mp hcert
    obtain ⟨hC,hRoot,hNorm⟩ := scalarConstraint_values t v s a hPoints h₀ h₁ hA (fun i => heq (.inr i))
    let u (i : ProjectivePatchIndex a.2) := v i
    have hLift : dehomogenizedLift a.2 u = v := by
      funext i
      by_cases hi : i = a.2.succ
      · simp [dehomogenizedLift, hi, hNorm]
      · simp [dehomogenizedLift, hi, u]
    let x := (modelToPatch a.2).symm u
    have hx : modelToPatch a.2 x = u := (modelToPatch a.2).apply_symm_apply u
    let z := ambientChartParametrization a x
    have hz : z ∈ cubicProjectiveJacobianLocus A := by
      apply (cubicProjectiveJacobian_single_chart A a x).mpr
      dsimp only
      rw [hx,hLift]
      exact ⟨by simpa only [evalIncidence_jacobian t s v a hC,Option.elim_none] using heq (.inl none),
        fun i => by simpa only [evalIncidence_jacobian t s v a hC,Option.elim_some] using heq (.inl (some i))⟩
    obtain ⟨o,ho⟩ := hsub hz
    have he : projectivePatchMap a.1 a.2 u = finiteAmbientInclusion
        (sectionBase r o, Projectivization.mk' ℂ (sectionFibre o)) := by
      rw [← movingSectionAmbientPoint_eq_chartInclusion t.rows t.gamma o]
      rw [← hx]
      exact ho.symm
    have hcuts := (chart_section_eq_iff_cuts r a u o).mp he
    rw [hLift] at hcuts
    apply hn
    rw [evalIncidence_inequation, hRoot]
    rcases show o = 0 ∨ o = 1 by omega with rfl | rfl
    · exact mul_eq_zero.mpr (Or.inl (hcuts j))
    · exact mul_eq_zero.mpr (Or.inr (hcuts k))
  · intro ht
    rw [Set.not_subset] at ht
    obtain ⟨z,hz,hn⟩ := ht
    obtain ⟨a,ha⟩ := ambientAnalyticCharts_cover z
    rw [ambientAnalyticChart_source] at ha
    obtain ⟨x,rfl⟩ := ha
    let u := modelToPatch a.2 x
    let v := dehomogenizedLift a.2 u
    have hNorm : v a.2.succ = 1 := by simp [v,dehomogenizedLift]
    obtain ⟨hC,hscalar⟩ := scalarTuple_satisfies_constraints t v a hNorm hPoints h₀ h₁ hA
    have hJac := (cubicProjectiveJacobian_single_chart A a x).mp hz
    have hcuts (o : Fin 2) : ∃ i, sectionCut a.1 r o v i ≠ 0 := by
      by_contra hc
      apply hn
      refine ⟨o,?_⟩
      rw [movingSectionAmbientPoint_eq_chartInclusion]
      apply ((chart_section_eq_iff_cuts r a u o).mpr ?_).symm
      intro i
      by_contra hi
      exact hc ⟨i,hi⟩
    obtain ⟨j,hj⟩ := hcuts 0
    obtain ⟨k,hk⟩ := hcuts 1
    simp only [branchExtraJacobianIncidence, mem_iUnion]
    refine ⟨a,j,k,(affinePoint_mem_projectedIncidence_iff t a j k).mpr ?_⟩
    refine ⟨v, scalarTuple t, ?_,?_⟩
    · rintro ((i | i) | i)
      · rw [evalIncidence_jacobian t (scalarTuple t) v a hC]
        exact hJac.1
      · rw [evalIncidence_jacobian t (scalarTuple t) v a hC]
        exact hJac.2 i
      · exact hscalar i
    · rw [evalIncidence_inequation]
      exact mul_ne_zero hj hk

/-- Analytic exclusion over a nonempty Euclidean open of branch points
produces a nonempty principal Zariski open on the branch and pivot
chart. The open meets the supplied Euclidean neighborhood. -/
theorem branch_extraJacobian_excluded_on_principalOpen
    {U : Set CubicBranchParameter} (hU : IsOpen U) (hU₀ : U.Nonempty)
    (hGood : ∀ t ∈ U, Function.Injective (t.points ∘ Sum.inl) ∧
      t.rows.entries 0 2 ≠ 0 ∧ t.rows.entries 1 2 ≠ 0 ∧ (coefficients t.rows t.gamma).a5Base ≠ 0)
    (hAvoid : ∀ t ∈ U, cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) ⊆
      range (movingSectionAmbientPoint t.rows t.gamma)) :
    ∃ d : MvPolynomial CubicBranchParameterIndex ℂ, d ≠ 0 ∧
      (∃ t ∈ U, eval t d ≠ 0) ∧
      ∀ t : CubicBranchParameter, eval t d ≠ 0 →
        Function.Injective (t.points ∘ Sum.inl) → t.rows.entries 0 2 ≠ 0 → t.rows.entries 1 2 ≠ 0 →
        (coefficients t.rows t.gamma).a5Base ≠ 0 →
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
          range (movingSectionAmbientPoint t.rows t.gamma) := by
  obtain ⟨d,hd,hdisj⟩ := exists_basicOpen_avoiding isConstructible_branchExtraJacobianIncidence hU hU₀
    (fun t ht hb => by
      obtain ⟨hP,h₀,h₁,hA⟩ := hGood t ht
      exact ((affinePoint_mem_branchExtraJacobianIncidence_iff t hP h₀ h₁ hA).mp hb) (hAvoid t ht))
  refine ⟨d,hd,exists_nonzero_evaluation_in_open d hd hU hU₀,fun t ht hP h₀ h₁ hA => ?_⟩
  apply le_antisymm
  · have h := Set.disjoint_left.mp hdisj ((affinePoint_mem_basicOpen t d).mpr ht)
    exact not_not.mp (mt (affinePoint_mem_branchExtraJacobianIncidence_iff t hP h₀ h₁ hA).mpr h)
  · rintro _ ⟨j,rfl⟩
    exact movingSectionAmbientPoint_mem_projectiveJacobian t.rows t.gamma h₀ hA j

#print axioms chart_section_eq_iff_cuts
#print axioms affinePoint_mem_branchExtraJacobianIncidence_iff
#print axioms branch_extraJacobian_excluded_on_principalOpen

end

end MumfordUpstream.CubicAmbientTopology
