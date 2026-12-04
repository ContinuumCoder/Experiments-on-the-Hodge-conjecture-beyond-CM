import Mumford.CyclicPeriodFinitePathRank
import Mumford.CyclicPeriodProjectivization

/-! A finite collection of closed covering words can be transported
using a single root on the compact union of their base paths. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Set MeasureTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {b : CoverType} {p : IncidenceIndex → ℂ}

def CoverPeriodWord.baseSupport {x y : unbranchedCover b p} : CoverPeriodWord x y → Set ℂ
  | .nil _ => ∅
  | .segment P => P.base '' uIcc (0:ℝ) 1
  | .append P Q => P.baseSupport ∪ Q.baseSupport
  | .reverse P => P.baseSupport

theorem CoverPeriodWord.baseSupport_compact {x y : unbranchedCover b p} (W : CoverPeriodWord x y) :
    IsCompact W.baseSupport := by
  induction W with
  | nil => exact isCompact_empty
  | segment P => exact isCompact_uIcc.image_of_continuousOn P.continuous_base
  | append P Q hP hQ => exact hP.union hQ
  | reverse P hP => exact hP

theorem CoverPeriodWord.baseSupport_avoids_branches {x y : unbranchedCover b p} (W : CoverPeriodWord x y) :
    W.baseSupport ⊆ (range p)ᶜ := by
  induction W with
  | nil => exact empty_subset _
  | segment P =>
    rintro t ⟨s,hs,rfl⟩
    exact P.avoids_branches s hs
  | append P Q hP hQ => exact union_subset hP hQ
  | reverse P hP => exact hP

theorem indexedClosedWords_compact_baseSupport {ι : Type} [Finite ι] (W : ι → ClosedPeriodWord b p) :
    IsCompact (⋃ i, (W i).2.baseSupport) ∧ (⋃ i, (W i).2.baseSupport) ⊆ (range p)ᶜ := by
  exact ⟨isCompact_iUnion (fun i => (W i).2.baseSupport_compact),iUnion_subset (fun i => (W i).2.baseSupport_avoids_branches)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def CoverIntervalPath.wordSegmentPeriod (P : CoverIntervalPath b p) (u : E → ℂ → ℂ) (e : E) : ℂ :=
  ∫ t in (0:ℝ)..1, deriv P.base t * (u e (P.base t) * P.lift t)⁻¹

def CoverPeriodWord.transportedPeriod {x y : unbranchedCover b p} (u : E → ℂ → ℂ) : CoverPeriodWord x y → E → ℂ
  | .nil _ => fun _ => 0
  | .segment P => P.wordSegmentPeriod u
  | .append P Q => fun e => P.transportedPeriod u e + Q.transportedPeriod u e
  | .reverse P => fun e => -(P.transportedPeriod u e)

def CoverPeriodWord.transportedDerivative {x y : unbranchedCover b p}
    (D : CoverIntervalPath b p → E →L[ℂ] ℂ) : CoverPeriodWord x y → E →L[ℂ] ℂ
  | .nil _ => 0
  | .segment P => D P
  | .append P Q => P.transportedDerivative D + Q.transportedDerivative D
  | .reverse P => -P.transportedDerivative D

/-- Differentiability of transported segment integrals gives the
derivative on a closed word with its actual orientation signs. -/
theorem CoverPeriodWord.transportedPeriod_hasStrictFDerivAt {x y : unbranchedCover b p} (W : CoverPeriodWord x y)
    (u : E → ℂ → ℂ) (e₀ : E) (K : Set ℂ) (hW : W.baseSupport ⊆ K)
    (D : CoverIntervalPath b p → E →L[ℂ] ℂ)
    (hD : ∀ P : CoverIntervalPath b p, P.base '' uIcc (0:ℝ) 1 ⊆ K → HasStrictFDerivAt (P.wordSegmentPeriod u) (D P) e₀) :
    HasStrictFDerivAt (W.transportedPeriod u) (W.transportedDerivative D) e₀ := by
  induction W with
  | nil => exact hasStrictFDerivAt_const _ _
  | segment P => exact hD P hW
  | append P Q hP hQ => exact (hP (subset_union_left.trans hW)).add (hQ (subset_union_right.trans hW))
  | reverse P hP => exact (hP hW).neg

theorem CoverPeriodWord.transportedPeriod_central {x y : unbranchedCover b p} (W : CoverPeriodWord x y)
    (u : E → ℂ → ℂ) (e₀ : E) (K : Set ℂ) (hW : W.baseSupport ⊆ K) (hu : ∀ t ∈ K, u e₀ t = 1) :
    W.transportedPeriod u e₀ = -(W.periodLinearMap (normalizedPeriodTangentInclusion (0,1))) := by
  induction W with
  | nil => simp [transportedPeriod,periodLinearMap]
  | segment P =>
    change (∫ t in (0:ℝ)..1, deriv P.base t * (u e₀ (P.base t) * P.lift t)⁻¹) =
      -(∫ t in (0:ℝ)..1, deriv P.base t * (periodCoefficient b p (P.base t) (normalizedPeriodTangentInclusion (0,1)) / P.lift t))
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have hh := hu (P.base t) (hW ⟨t,ht,rfl⟩)
    simp only [normalizedPeriodTangentInclusion_scale,hh,one_mul]
    have hCoeff : periodCoefficient b p (P.base t) (0,1) = -1 := by
      rw [periodCoefficient_off_branches b p _ (P.avoids_branches t ht)]
      simp [periodVelocityPolynomial]
    rw [hCoeff,neg_div,one_div,mul_neg,neg_neg]
  | append P Q hP hQ =>
    change P.transportedPeriod u e₀ + Q.transportedPeriod u e₀ =
      -(P.periodLinearMap (normalizedPeriodTangentInclusion (0,1)) + Q.periodLinearMap (normalizedPeriodTangentInclusion (0,1)))
    rw [hP (subset_union_left.trans hW),hQ (subset_union_right.trans hW),neg_add]
  | reverse P hP =>
    change -(P.transportedPeriod u e₀) = -(-(P.periodLinearMap (normalizedPeriodTangentInclusion (0,1))))
    rw [hP hW]

theorem CoverPeriodWord.transportedDerivative_normalized {x y : unbranchedCover b p} (W : CoverPeriodWord x y)
    (D : CoverIntervalPath b p → (Fin 5 → ℂ) →L[ℂ] ℂ) (K : Set ℂ) (hW : W.baseSupport ⊆ K)
    (hD : ∀ P : CoverIntervalPath b p, P.base '' uIcc (0:ℝ) 1 ⊆ K → ∀ v,
      D P v = P.periodLinearMap (normalizedPeriodTangentInclusion (v,0))) (v : Fin 5 → ℂ) :
    W.transportedDerivative D v = W.periodLinearMap (normalizedPeriodTangentInclusion (v,0)) := by
  induction W with
  | nil => rfl
  | segment P => exact hD P hW v
  | append P Q hP hQ => exact congrArg₂ (· + ·) (hP (subset_union_left.trans hW)) (hQ (subset_union_right.trans hW))
  | reverse P hP => exact congrArg Neg.neg (hP hW)

/-- The finite interval calculations give a local open chart for the
six chosen closed words when their segments use the same transport. -/
theorem transportedClosedWordRatios_open
    (W : Fin 6 → ClosedPeriodWord b p)
    (hDetect : Function.Injective (fun v : NormalizedPeriodTangents => fun i =>
      (W i).2.periodLinearMap (normalizedPeriodTangentInclusion v)))
    (hFirst : (W 0).2.periodLinearMap (normalizedPeriodTangentInclusion (0,1)) ≠ 0)
    (u : (Fin 5 → ℂ) → ℂ → ℂ) (e₀ : Fin 5 → ℂ) (K : Set ℂ)
    (hW : ∀ i, (W i).2.baseSupport ⊆ K) (hu : ∀ t ∈ K, u e₀ t = 1)
    (D : CoverIntervalPath b p → (Fin 5 → ℂ) →L[ℂ] ℂ)
    (hSeg : ∀ P : CoverIntervalPath b p, P.base '' uIcc (0:ℝ) 1 ⊆ K → HasStrictFDerivAt (P.wordSegmentPeriod u) (D P) e₀)
    (hD : ∀ P : CoverIntervalPath b p, P.base '' uIcc (0:ℝ) 1 ⊆ K → ∀ v,
      D P v = P.periodLinearMap (normalizedPeriodTangentInclusion (v,0)))
    (V : Set (Fin 5 → ℂ)) (hV : IsOpen V) (he₀ : e₀ ∈ V) :
    let F := fun e i => (W i).2.transportedPeriod u e
    ∃ U : Set (Fin 5 → ℂ), IsOpen U ∧ normalizedPeriodRatios F e₀ ∈ U ∧
      U ⊆ normalizedPeriodRatios F '' (V ∩ {e | F e 0 ≠ 0}) := by
  intro F
  let G := ContinuousLinearMap.pi (fun i => (W i).2.transportedDerivative D)
  have hF : HasStrictFDerivAt F G e₀ := by
    apply hasStrictFDerivAt_pi.mpr
    intro i
    exact (W i).2.transportedPeriod_hasStrictFDerivAt u e₀ K (hW i) D hSeg
  have hCentral (i : Fin 6) : F e₀ i = -(W i).2.periodLinearMap (normalizedPeriodTangentInclusion (0,1)) :=
    (W i).2.transportedPeriod_central u e₀ K (hW i) hu
  have hNonzero : F e₀ 0 ≠ 0 := by rw [hCentral]; exact neg_ne_zero.mpr hFirst
  have hLine (v : Fin 5 → ℂ) (c : ℂ) (hv : ∀ i, G v i = c * F e₀ i) : v = 0 := by
    have hSplit : (v,c) = (v,0) + c • ((0,1) : NormalizedPeriodTangents) := by
      apply Prod.ext <;> simp
    have hEval (i : Fin 6) : (W i).2.periodLinearMap (normalizedPeriodTangentInclusion (v,c)) = 0 := by
      let l := (W i).2.periodLinearMap
      have he : G v i = l (normalizedPeriodTangentInclusion (v,0)) :=
        (W i).2.transportedDerivative_normalized D K (hW i) hD v
      rw [hSplit,map_add,map_smul,map_add,map_smul,← he,hv,hCentral,smul_eq_mul]
      ring
    have he : (fun i => (W i).2.periodLinearMap (normalizedPeriodTangentInclusion (v,c))) =
        (fun i => (W i).2.periodLinearMap (normalizedPeriodTangentInclusion 0)) :=
      funext (fun i => (hEval i).trans (by simp))
    have hz : (v,c) = (0 : NormalizedPeriodTangents) := hDetect he
    exact congrArg Prod.fst hz
  exact normalizedPeriodRatios_open_image F e₀ G hF hNonzero hLine V hV he₀

#print axioms indexedClosedWords_compact_baseSupport
#print axioms CoverPeriodWord.transportedPeriod_hasStrictFDerivAt
#print axioms CoverPeriodWord.transportedPeriod_central
#print axioms CoverPeriodWord.transportedDerivative_normalized
#print axioms transportedClosedWordRatios_open

end

end Mumford.CyclicPeriodField
