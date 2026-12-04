import Mumford.ConvergentComplexCoefficients
import Mumford.AnalyticCriticalPullback
import Mumford.NewtonMonomialRatios
import Mumford.CubicAnalyticCorrection

/-! A joint analytic inverse for the polynomial corrections along a
convergent sequence of frames. -/

namespace Mumford.CubicPlaneConfiguration

open Mumford.Cubic MvPolynomial Filter
open scoped Topology ContDiff

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private abbrev Cc := ConvergentComplexCoefficients
private abbrev BranchSpace := Fin 4 → ℂ
private abbrev CoeffSpace (D : Fin 4 → BranchPolynomial Cc) := (i : Fin 4) → (D i).support → ℂ
private abbrev JointSpace (D : Fin 4 → BranchPolynomial Cc) := CoeffSpace D × BranchSpace

private def jointCorrection (D : Fin 4 → BranchPolynomial Cc) (v : JointSpace D) : JointSpace D :=
  (v.1, fun i => v.2 i + ∑ a : (D i).support, v.1 i a * monomialValue v.2 a)

private def coefficientPoint (D : Fin 4 → BranchPolynomial Cc) (j : Option ℕ) : CoeffSpace D :=
  fun i a => convergentComplexEval j ((D i).coeff a)

private theorem monomial_eval (a : Fin 4 →₀ ℕ) (k : ℂ) (x : BranchSpace) :
    eval x (monomial a k) = k * monomialValue x a := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

private theorem jointCorrection_eval (D : Fin 4 → BranchPolynomial Cc) (j : Option ℕ) (x : BranchSpace) :
    jointCorrection D (coefficientPoint D j, x) =
      (coefficientPoint D j, analyticCorrection (fun i => (D i).map (convergentComplexEval j)) x) := by
  apply Prod.ext
  · rfl
  · funext i
    change x i + ∑ a : (D i).support, coefficientPoint D j i a * monomialValue x a =
      x i + eval x ((D i).map (convergentComplexEval j))
    simp only [coefficientPoint]
    rw [Finset.univ_eq_attach, Finset.sum_attach (D i).support
      (fun a => convergentComplexEval j ((D i).coeff a) * monomialValue x a)]
    conv_rhs => rw [(D i).as_sum]
    simp only [map_sum, map_monomial, monomial_eval]

private theorem monomial_zero_of_degree_two (a : Fin 4 →₀ ℕ) (ha : a.degree = 2) :
    monomialValue (0 : BranchSpace) a = 0 := by
  have hn : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    omega
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact zero_pow (Finsupp.mem_support_iff.mp hi)

private theorem monomial_hasFDerivAt_zero (a : Fin 4 →₀ ℕ) (ha : a.degree = 2) :
    HasFDerivAt (fun x : BranchSpace => monomialValue x a) (0 : BranchSpace →L[ℂ] ℂ) 0 := by
  have hp (i : Fin 4) : eval (0 : BranchSpace) (pderiv i (monomial a (1 : ℂ))) = 0 := by
    have hne : Finsupp.single i 1 ≠ a := by
      intro h
      rw [← h,Finsupp.degree_single] at ha
      omega
    rw [eval_zero,constantCoeff_eq,coeff_pderiv]
    simp [coeff_monomial, Ne.symm hne]
  have h := eval_hasFDerivAt_zero_of_partials (monomial a (1 : ℂ)) (0 : BranchSpace) hp
  simpa only [monomial_eval, one_mul] using h

private theorem jointCorrection_contDiff (D : Fin 4 → BranchPolynomial Cc) :
    ContDiff ℂ 1 (jointCorrection D) := by
  let F := ContinuousLinearMap.fst ℂ (CoeffSpace D) BranchSpace
  let S := ContinuousLinearMap.snd ℂ (CoeffSpace D) BranchSpace
  have hcoord (i : Fin 4) : ContDiff ℂ 1 (fun v : JointSpace D => v.2 i) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).comp S).contDiff
  have hterm (i : Fin 4) (a : (D i).support) : ContDiff ℂ 1 (fun v : JointSpace D => v.1 i a) :=
    ((ContinuousLinearMap.proj (R := ℂ) a).comp ((ContinuousLinearMap.proj i).comp F)).contDiff
  have hprod (a : Fin 4 →₀ ℕ) (s : Finset (Fin 4)) :
      ContDiff ℂ 1 (fun v : JointSpace D => ∏ k ∈ s, v.2 k ^ a k) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contDiff_const : ContDiff ℂ 1 (fun _ : JointSpace D => (1 : ℂ)))
    | insert k s hs ih =>
      simp only [Finset.prod_insert hs]
      exact ((hcoord k).pow _).mul ih
  apply F.contDiff.prodMk
  apply contDiff_pi.mpr
  intro i
  refine (hcoord i).add (ContDiff.sum (fun (a : (D i).support) _ => ?_))
  exact (hterm i a).mul (hprod a Finset.univ)

private theorem jointCorrection_fixed_at_zero (D : Fin 4 → BranchPolynomial Cc)
    (hD : ∀ i, (D i).IsHomogeneous 2) (a₀ : CoeffSpace D) : jointCorrection D (a₀, 0) = (a₀, 0) := by
  apply Prod.ext
  · rfl
  · funext i
    change (0 : ℂ) + (∑ a : (D i).support, a₀ i a * monomialValue (0 : BranchSpace) a) = 0
    rw [zero_add]
    apply Finset.sum_eq_zero
    intro a _
    have hd : a.val.degree = 2 := by
      rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
      exact hD i (mem_support_iff.mp a.property)
    rw [monomial_zero_of_degree_two _ hd, mul_zero]

private theorem jointCorrection_hasFDerivAt (D : Fin 4 → BranchPolynomial Cc)
    (hD : ∀ i, (D i).IsHomogeneous 2) (a₀ : CoeffSpace D) :
    HasFDerivAt (jointCorrection D)
      (ContinuousLinearEquiv.refl ℂ (JointSpace D) : JointSpace D →L[ℂ] JointSpace D) (a₀, 0) := by
  let z : JointSpace D := (a₀, 0)
  let F := ContinuousLinearMap.fst ℂ (CoeffSpace D) BranchSpace
  let S := ContinuousLinearMap.snd ℂ (CoeffSpace D) BranchSpace
  have hSide : HasFDerivAt (fun v : JointSpace D => (jointCorrection D v).2) S z := by
    rw [hasFDerivAt_pi']
    intro i
    have hBase : HasFDerivAt (fun v : JointSpace D => v.2 i)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).comp S) z :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).comp S).hasFDerivAt
    have hCoeff (a : (D i).support) : HasFDerivAt (fun v : JointSpace D => v.1 i a * monomialValue v.2 a)
        (0 : JointSpace D →L[ℂ] ℂ) z := by
      have hd : a.val.degree = 2 := by
        rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
        exact hD i (mem_support_iff.mp a.property)
      let A : JointSpace D →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj a).comp ((ContinuousLinearMap.proj i).comp F)
      have hA : HasFDerivAt (fun v : JointSpace D => v.1 i a) A z := A.hasFDerivAt
      have hM := (monomial_hasFDerivAt_zero a hd).comp z S.hasFDerivAt
      rw [ContinuousLinearMap.zero_comp] at hM
      have h := hA.mul hM
      change HasFDerivAt (fun v : JointSpace D => v.1 i a * monomialValue v.2 a)
        (a₀ i a • (0 : JointSpace D →L[ℂ] ℂ) + monomialValue (0 : BranchSpace) a • A) z at h
      have hzero : a₀ i a • (0 : JointSpace D →L[ℂ] ℂ) + (0 : ℂ) • A = 0 := by
        apply ContinuousLinearMap.ext
        intro b
        simp only [add_apply,smul_apply,zero_apply,smul_zero,zero_smul,add_zero]
      rw [monomial_zero_of_degree_two _ hd, hzero] at h
      exact h
    have hSum := HasFDerivAt.fun_sum (u := Finset.univ) (fun a _ => hCoeff a)
    have h := hBase.add hSum
    simp only [Finset.sum_const_zero, add_zero] at h
    exact h
  have h := F.hasFDerivAt.prodMk hSide
  have hid : F.prod S = (ContinuousLinearEquiv.refl ℂ (JointSpace D) : JointSpace D →L[ℂ] JointSpace D) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [hid] at h
  exact h

/-- The inverses of the actual quadratic corrections can be chosen
coherently near a convergent configuration. If the corrected image
approaches the origin, the preimage does as well. -/
theorem convergent_corrections_have_preimages
    (D : Fin 4 → BranchPolynomial Cc) (hD : ∀ i, (D i).IsHomogeneous 2)
    (v : ℕ → BranchSpace) (hv : Tendsto v atTop (𝓝 0)) :
    ∃ u : ℕ → BranchSpace, Tendsto u atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, analyticCorrection (fun i => (D i).map (convergentComplexEval (some n))) (u n) = v n := by
  let a₀ := coefficientPoint D none
  let z₀ : JointSpace D := (a₀, 0)
  let c := jointCorrection_contDiff D |>.contDiffAt (x := z₀)
  let d := jointCorrection_hasFDerivAt D hD a₀
  let E := c.toOpenPartialHomeomorph (jointCorrection D) d (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have hs : z₀ ∈ E.source := c.mem_toOpenPartialHomeomorph_source d (by decide)
  have hEq : E z₀ = z₀ := jointCorrection_fixed_at_zero D hD a₀
  have ht : z₀ ∈ E.target := hEq ▸ E.map_source hs
  have hinv : E.symm z₀ = z₀ := (congrArg E.symm hEq.symm).trans (E.left_inv hs)
  let z (n : ℕ) : JointSpace D := (coefficientPoint D (some n), v n)
  have hCoeff : Tendsto (fun n => coefficientPoint D (some n)) atTop (𝓝 a₀) := by
    refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun a => ?_))
    exact convergentComplexEval_tendsto ((D i).coeff a)
  have hz : Tendsto z atTop (𝓝 z₀) := hCoeff.prodMk_nhds hv
  let w (n : ℕ) := E.symm (z n)
  have hw : Tendsto w atTop (𝓝 z₀) := by
    have h := (E.continuousAt_symm ht).tendsto.comp hz
    rw [hinv] at h
    exact h
  refine ⟨fun n => (w n).2, (continuous_snd.tendsto z₀).comp hw, ?_⟩
  filter_upwards [hz.eventually (E.open_target.mem_nhds ht)] with n hn
  have hright : jointCorrection D (w n) = z n := E.right_inv hn
  have ha : (w n).1 = coefficientPoint D (some n) := congrArg Prod.fst hright
  have he : w n = (coefficientPoint D (some n), (w n).2) := Prod.ext ha rfl
  rw [he, jointCorrection_eval] at hright
  exact congrArg Prod.snd hright

#print axioms convergent_corrections_have_preimages

end

end Mumford.CubicPlaneConfiguration
