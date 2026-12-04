import Mumford.CubicPlaneParameters
import Mumford.CubicMovingFrameLinear
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Inverting the two moving Newton frames over the configuration chart -/

namespace Mumford.CubicPlaneConfiguration

open Mumford.CubicDivisorTransition Matrix

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

private def frameVector (A : CubicCoefficients R) (h : R) (j : Fin 2) (v : Fin 4 → R) : Fin 4 → R :=
  let d : Fin 5 → R := ![v 0, v 1, v 2, v 3, 0]
  let o : Fin 5 → R := ![h, 0, -1, 1, 0]
  let p := if j = 0 then 3 * finiteLinearDirection A.a6 0 d else finiteLinearDirection A.v o d
  let q := if j = 0 then 2 * finiteLinearDirection A.j7 0 d else v 1
  let r := if j = 0 then finiteLinearDirection A.j8 0 d else 30 * finiteLinearDirection A.u o d
  ![p, q, r, v 0 + p + q + r]

private theorem frameVector_map (i : R →+* S) (A : CubicCoefficients R)
    (h : R) (j : Fin 2) (v : Fin 4 → R) (l : Fin 4) :
    i (frameVector A h j v l) = frameVector (A.map i) (i h) j (i ∘ v) l := by
  by_cases hj : j = 0 <;> fin_cases l <;>
    simp [frameVector, finiteLinearDirection, CubicCoefficients.map, LinearCoefficients.map, hj, map_ofNat]

/-- The matrices of the two linear changes on the branch variables. -/
def sectionFrame (A : CubicCoefficients R) (h : R) (j : Fin 2) : Matrix (Fin 4) (Fin 4) R :=
  fun l m => frameVector A h j (Pi.single m 1) l

theorem sectionFrame_map (i : R →+* S) (A : CubicCoefficients R) (h : R) (j : Fin 2) :
    (sectionFrame A h j).map i = sectionFrame (A.map i) (i h) j := by
  ext l m
  rw [Matrix.map_apply, sectionFrame, frameVector_map]
  have he : i ∘ Pi.single m (1 : R) = Pi.single m (1 : S) := by
    funext l
    by_cases hl : l = m <;> simp [hl]
  rw [he]
  rfl

theorem sectionFrame_mulVec (A : CubicCoefficients R) (h : R) (j : Fin 2) (v : Fin 4 → R) :
    (sectionFrame A h j).mulVec v = frameVector A h j v := by
  funext l
  by_cases hj : j = 0 <;> fin_cases l <;>
    simp [sectionFrame, frameVector, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply,
      finiteLinearDirection, hj] <;> ring

def sectionFrameDeterminant : SecondSectionChart :=
  ∏ j, (sectionFrame secondSectionChartCoefficients universalSecondSectionRoot j).det

def FrameChart := Localization.Away sectionFrameDeterminant

instance : CommRing FrameChart :=
  inferInstanceAs (CommRing (Localization.Away sectionFrameDeterminant))

instance : Algebra SecondSectionChart FrameChart :=
  inferInstanceAs (Algebra SecondSectionChart (Localization.Away sectionFrameDeterminant))

instance : IsLocalization.Away sectionFrameDeterminant FrameChart :=
  inferInstanceAs (IsLocalization.Away sectionFrameDeterminant (Localization.Away sectionFrameDeterminant))

def frameChartMap : SecondSectionChart →+* FrameChart := algebraMap _ _

private def frameDetInverse : FrameChart := IsLocalization.Away.invSelf sectionFrameDeterminant

private def unmappedFrame (j : Fin 2) : Matrix (Fin 4) (Fin 4) SecondSectionChart :=
  sectionFrame secondSectionChartCoefficients universalSecondSectionRoot j

def chartFrame (j : Fin 2) : Matrix (Fin 4) (Fin 4) FrameChart :=
  (unmappedFrame j).map frameChartMap

/-- The simultaneous inversion of the two determinants gives a regular
inverse of each frame. The expression is the corresponding adjugate. -/
def chartFrameInverse (j : Fin 2) : Matrix (Fin 4) (Fin 4) FrameChart :=
  (frameChartMap (unmappedFrame (1 - j)).det * frameDetInverse) • ((unmappedFrame j).adjugate.map frameChartMap)

private theorem unmappedFrame_det_mul_other (j : Fin 2) :
    (unmappedFrame j).det * (unmappedFrame (1 - j)).det = sectionFrameDeterminant := by
  calc
    (unmappedFrame j).det * (unmappedFrame (1 - j)).det = (unmappedFrame 0).det * (unmappedFrame 1).det := by
      fin_cases j
      · rfl
      · exact mul_comm _ _
    _ = sectionFrameDeterminant := (Fin.prod_univ_two (fun l => (unmappedFrame l).det)).symm

private theorem chartFrame_scalar_cancel (j : Fin 2) :
    (frameChartMap (unmappedFrame (1 - j)).det * frameDetInverse) *
      frameChartMap (unmappedFrame j).det = 1 := by
  rw [mul_right_comm, ← map_mul, mul_comm (unmappedFrame (1 - j)).det, unmappedFrame_det_mul_other]
  exact IsLocalization.Away.mul_invSelf (S := FrameChart) sectionFrameDeterminant

private theorem map_mul_smulAdjugate_eq_one (i : R →+* S) (A : Matrix (Fin 4) (Fin 4) R) (c : S)
    (h : c * i A.det = 1) : A.map i * (c • A.adjugate.map i) = 1 := by
  have hm : A.map i * A.adjugate.map i = i A.det • 1 := by
    rw [← Matrix.map_mul, Matrix.mul_adjugate]
    ext p q
    by_cases hp : p = q <;> simp [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, hp]
  rw [Matrix.mul_smul, hm, smul_smul, h, one_smul]

private theorem map_smulAdjugate_mul_eq_one (i : R →+* S) (A : Matrix (Fin 4) (Fin 4) R) (c : S)
    (h : c * i A.det = 1) : (c • A.adjugate.map i) * A.map i = 1 := by
  have hm : A.adjugate.map i * A.map i = i A.det • 1 := by
    rw [← Matrix.map_mul, Matrix.adjugate_mul]
    ext p q
    by_cases hp : p = q <;> simp [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, hp]
  rw [Matrix.smul_mul, hm, smul_smul, h, one_smul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem chartFrame_mul_inverse (j : Fin 2) : chartFrame j * chartFrameInverse j = 1 := by
  exact map_mul_smulAdjugate_eq_one (R := SecondSectionChart) (S := FrameChart)
    frameChartMap (unmappedFrame j) _ (chartFrame_scalar_cancel j)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem chartFrameInverse_mul (j : Fin 2) : chartFrameInverse j * chartFrame j = 1 := by
  exact map_smulAdjugate_mul_eq_one (R := SecondSectionChart) (S := FrameChart)
    frameChartMap (unmappedFrame j) _ (chartFrame_scalar_cancel j)

private abbrev witness := witnessRows ℚ

private theorem witnessFirstPivot : witness.entries 0 2 ≠ 0 := by norm_num [witness, witnessRows]
private theorem witnessSecondPivot : witness.entries 1 2 ≠ 0 := by norm_num [witness, witnessRows]
private theorem witnessSectionCoefficient : (coefficients witness 8).a5Base ≠ 0 := by
  norm_num [witness, witnessRows, coefficients, uCoefficients]

/-- Evaluation at the original incidence witness on the second section chart. -/
def witnessSectionEvaluation : SecondSectionChart →+* ℚ :=
  sectionChartEvaluation witness 8 witnessFirstPivot witnessSecondPivot witnessSectionCoefficient

theorem witnessSectionEvaluation_coefficients :
    secondSectionChartCoefficients.map witnessSectionEvaluation = coefficients witness 8 :=
  secondSectionChartCoefficients_specialize witness 8 witnessFirstPivot witnessSecondPivot witnessSectionCoefficient

theorem witnessSectionEvaluation_root : witnessSectionEvaluation universalSecondSectionRoot = -5 := by
  rw [witnessSectionEvaluation, universalSecondSectionRoot_specialize]
  norm_num [witness, witnessRows, coefficients, uCoefficients]

private theorem witnessFrame_surjective (j : Fin 2) :
    Function.Surjective ((sectionFrame (coefficients witness 8) (-5) j).mulVec) := by
  obtain ⟨h₀, h₁⟩ := sectionLinearFrames_witness_bijective (K := ℚ)
  fin_cases j
  · convert h₀.2 using 1
    funext v l
    rw [sectionFrame_mulVec]
    fin_cases l <;> rfl
  · convert h₁.2 using 1
    funext v l
    rw [sectionFrame_mulVec]
    fin_cases l <;> rfl

theorem witnessSectionEvaluation_det_ne_zero : witnessSectionEvaluation sectionFrameDeterminant ≠ 0 := by
  rw [sectionFrameDeterminant, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  rw [RingHom.map_det]
  change ((sectionFrame secondSectionChartCoefficients universalSecondSectionRoot j).map witnessSectionEvaluation).det ≠ 0
  rw [sectionFrame_map, witnessSectionEvaluation_coefficients, witnessSectionEvaluation_root]
  exact ((isUnit_iff_isUnit_det _).mp (mulVec_surjective_iff_isUnit.mp (witnessFrame_surjective j))).ne_zero

def frameChartEvaluation {K : Type*} [Field K] (i : SecondSectionChart →+* K)
    (hi : i sectionFrameDeterminant ≠ 0) : FrameChart →+* K :=
  IsLocalization.Away.lift (S := FrameChart) (g := i) sectionFrameDeterminant (isUnit_iff_ne_zero.mpr hi)

theorem frameChartEvaluation_map {K : Type*} [Field K] (i : SecondSectionChart →+* K)
    (hi : i sectionFrameDeterminant ≠ 0) (x : SecondSectionChart) :
    frameChartEvaluation i hi (frameChartMap x) = i x :=
  IsLocalization.Away.lift_eq (S := FrameChart) (g := i) _ (isUnit_iff_ne_zero.mpr hi) x

def witnessFrameEvaluation : FrameChart →+* ℚ :=
  frameChartEvaluation witnessSectionEvaluation witnessSectionEvaluation_det_ne_zero

#print axioms sectionFrame_map
#print axioms sectionFrame_mulVec
#print axioms chartFrame_mul_inverse
#print axioms chartFrameInverse_mul
#print axioms witnessSectionEvaluation_det_ne_zero

end

end Mumford.CubicPlaneConfiguration
