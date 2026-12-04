import OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance
import OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean

/-! A square with endpoints (-2,1) and (-1,2) has one positively
oriented shuffle triangle through the origin. Its vertices are the
images of the standard local triangle under an explicit isotopy. -/

namespace MumfordUpstream.TransverseSquareOrientation

open CategoryTheory Matrix Topology
open OAI.AlgebraicTopology.LocalHomology
open OAI.AlgebraicTopology.Singular
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

abbrev RealPlane := Fin 2 → ℝ
abbrev realPlanePair := FundamentalClass.Singular.puncturedPair ℝ 2

private def triangleMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - 3*t, t; -t, 1 - 2*t]

private theorem triangleMatrix_det (t : ℝ) : (triangleMatrix t).det = 1 - 5*t + 7*t^2 := by
  rw [Matrix.det_fin_two]
  simp [triangleMatrix]
  ring

private theorem triangleMatrix_det_ne_zero (t : ℝ) : (triangleMatrix t).det ≠ 0 := by
  rw [triangleMatrix_det]
  have h := sq_nonneg (14*t - 5)
  intro hz
  nlinarith only [h, congrArg (28 * ·) hz]

private theorem triangleMatrix_zero : triangleMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [triangleMatrix, Matrix.one_apply]

private theorem triangleMatrix_mulVec_apply (t : ℝ) (x : RealPlane) :
    (triangleMatrix t).mulVec x =
      ![(1 - 3*t) * x 0 + t * x 1, -t * x 0 + (1 - 2*t) * x 1] := by
  ext i
  fin_cases i <;> simp [triangleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem triangleMatrix_continuous :
    Continuous (fun tx : unitInterval × RealPlane => (triangleMatrix tx.1.val).mulVec tx.2) := by
  simp_rw [triangleMatrix_mulVec_apply]
  apply continuous_pi
  intro j
  fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

private theorem triangleMatrix_mulVec_ne_zero (t : ℝ) (x : RealPlane) (hx : x ≠ 0) :
    (triangleMatrix t).mulVec x ≠ 0 := by
  intro h
  apply hx
  apply (triangleMatrix t).mulVec_injective_of_det_ne_zero (triangleMatrix_det_ne_zero t)
  simpa using h

/-- This map sends the ordered standard vertices to (-2,-1), (1,-1)
and (1,2), in that order. -/
def trianglePairMap : realPlanePair ⟶ realPlanePair :=
  TopPair.ofHom
    (TopCat.ofHom ⟨(triangleMatrix 1).mulVec, (triangleMatrix 1).mulVecLin.continuous_of_finiteDimensional⟩)
    (TopCat.ofHom ⟨fun x => ⟨(triangleMatrix 1).mulVec x.1, triangleMatrix_mulVec_ne_zero 1 x.1 x.2⟩,
      ((triangleMatrix 1).mulVecLin.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩)
    rfl

private def trianglePairHomotopy : TopPair.Homotopy (𝟙 realPlanePair) trianglePairMap where
  fst :=
    { toFun := fun tx => (triangleMatrix tx.1.val).mulVec tx.2
      continuous_toFun := triangleMatrix_continuous
      map_zero_left := fun x => by
        change (triangleMatrix 0).mulVec x = x
        rw [triangleMatrix_zero, Matrix.one_mulVec]
      map_one_left := fun _ => rfl }
  snd :=
    { toFun := fun tx =>
        ⟨(triangleMatrix tx.1.val).mulVec tx.2.1, triangleMatrix_mulVec_ne_zero _ _ tx.2.2⟩
      continuous_toFun := (triangleMatrix_continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => by
        apply Subtype.ext
        change (triangleMatrix 0).mulVec x.1 = x.1
        rw [triangleMatrix_zero, Matrix.one_mulVec]
      map_one_left := fun _ => rfl }
  w := rfl

/-- The first shuffle triangle gives the original positive orientation,
with the sign fixed by the isotopy on the punctured plane. -/
theorem trianglePairMap_preserves_standardLocalClass (R : Type) [CommRing R] :
    CohomologyTo.relativeHomologyMap R 2 trianglePairMap
      (FundamentalClass.Singular.standardLocalClass R 2) =
      FundamentalClass.Singular.standardLocalClass R 2 := by
  have h := RelativeHomotopyInvariance.TopPair.Homotopy.relativeHomologyMap_apply_eq
    (R := R) trianglePairHomotopy 2 (FundamentalClass.Singular.standardLocalClass R 2)
  simpa using h.symm

/-- The coordinates of the first shuffle triangle, ordered from left
to right then from bottom to top, in barycentric parameters. -/
theorem trianglePairMap_standardAffineSimplex
    (u : Convexity.StdSimplex ℝ (Fin 3)) :
    TopPair.Hom.fst trianglePairMap (FundamentalClass.Singular.standardAffineSimplex 2 u) =
      ![(-2) * u.weights 0 + u.weights 1 + u.weights 2,
        -u.weights 0 - u.weights 1 + 2 * u.weights 2] := by
  change (triangleMatrix 1).mulVec (FundamentalClass.Singular.standardAffineSimplex 2 u) = _
  rw [triangleMatrix_mulVec_apply]
  ext j
  fin_cases j <;> simp [FundamentalClass.Singular.standardAffineSimplex] <;> ring

#print axioms trianglePairMap_preserves_standardLocalClass
#print axioms trianglePairMap_standardAffineSimplex

end

end MumfordUpstream.TransverseSquareOrientation
