import MumfordUpstream.CubicAffineAmbientAnalyticProduct
import MumfordUpstream.CubicProjectiveTopology

/-! Diagonal coordinate changes act on the actual projective complex
points by the indicated scalings of a homogeneous representative. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory HomogeneousIdeal MvPolynomial
open CubicProjectiveBaseTransition CubicProjectiveTopology
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 520000

universe u
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

theorem coefficientProjectiveMap_id :
    coefficientProjectiveMap (RingHom.id R) = 𝟙 (Proj (gradedCoordinates R)) := by
  have h : coefficientGraded (RingHom.id R) = GradedRingHom.id _ := by
    apply DFunLike.ext
    intro q
    exact MvPolynomial.map_id q
  unfold coefficientProjectiveMap
  simp only [h, Proj.map_id]

theorem coefficientProjectiveMap_comp (f : R →+* S) (g : S →+* T) :
    coefficientProjectiveMap g ≫ coefficientProjectiveMap f =
      coefficientProjectiveMap (g.comp f) := by
  unfold coefficientProjectiveMap
  rw [← Proj.map_comp]
  congr 1
  apply DFunLike.ext
  intro q
  exact MvPolynomial.map_map f g q

theorem coefficientProjectiveMap_diagonal (f : R →+* S) (d : Fin 5 → Rˣ) :
    coefficientProjectiveMap f ≫ (projectiveDiagonalIso d).hom =
      (projectiveDiagonalIso (fun j => Units.map f (d j))).hom ≫ coefficientProjectiveMap f := by
  change Proj.map (coefficientGraded f) _ ≫ Proj.map (coordinateScaleGraded d) _ =
    Proj.map (coordinateScaleGraded fun j => Units.map f (d j)) _ ≫
      Proj.map (coefficientGraded f) _
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1
  have h : (coefficientGraded f).toRingHom.comp (coordinateScaleGraded d).toRingHom =
      (coordinateScaleGraded (fun j => Units.map f (d j))).toRingHom.comp
        (coefficientGraded f).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change coefficientGraded f (coordinateScaleGraded d (C a)) =
        coordinateScaleGraded (fun j => Units.map f (d j)) (coefficientGraded f (C a))
      simp
    · intro j
      change coefficientGraded f (coordinateScaleGraded d (X j)) =
        coordinateScaleGraded (fun j => Units.map f (d j)) (coefficientGraded f (X j))
      rw [coordinateScaleGraded_X, map_mul, coefficientGraded_C, coefficientGraded_X,
        coordinateScaleGraded_X]
      rfl
  apply DFunLike.ext
  intro q
  exact RingHom.congr_fun h q

def diagonalVector (d : Fin 5 → ℂˣ) (v : Fibre) : Fibre :=
  fun j => (d j : ℂ) * v j

private theorem eval_diagonal (d : Fin 5 → ℂˣ) (v : Fibre) :
    (MvPolynomial.eval v).comp (coordinateScaleGraded d).toRingHom =
      MvPolynomial.eval (diagonalVector d v) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.eval v (coordinateScaleGraded d (C a)) =
      MvPolynomial.eval (diagonalVector d v) (C a)
    simp
  · intro j
    change MvPolynomial.eval v (coordinateScaleGraded d (X j)) =
      MvPolynomial.eval (diagonalVector d v) (X j)
    simp [diagonalVector]

/-- Actual ordinary projective points commute with the diagonal
automorphism of their homogeneous coordinate ring. -/
theorem projectiveVectorPoint_diagonal (d : Fin 5 → ℂˣ) (v : Fibre) (hv : v ≠ 0)
    (hw : diagonalVector d v ≠ 0) :
    ProjectiveVectorPoint.projectiveVectorPoint v hv ≫ (projectiveDiagonalIso d).hom =
      ProjectiveVectorPoint.projectiveVectorPoint (diagonalVector d v) hw := by
  apply ext_of_apply_closedPoint_eq (ProjectiveSpace.projectiveSpaceToBase 4)
  · rw [Category.assoc]
    have h := projectiveDiagonalIso_over d
    change (projectiveDiagonalIso d).hom ≫ ProjectiveSpace.projectiveSpaceToBase 4 =
      ProjectiveSpace.projectiveSpaceToBase 4 at h
    rw [h]
    exact ProjectiveVectorPoint.projectiveVectorPoint_over_base v hv
  · exact ProjectiveVectorPoint.projectiveVectorPoint_over_base (diagonalVector d v) hw
  · apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.ext'
    intro a q hq
    let x : ProjectiveSpace.complexBase := IsLocalRing.closedPoint ℂ
    change coordinateScaleGraded d q ∈
      (ProjectiveVectorPoint.projectiveVectorPoint v hv x).asHomogeneousIdeal ↔
      q ∈ (ProjectiveVectorPoint.projectiveVectorPoint (diagonalVector d v) hw
        x).asHomogeneousIdeal
    have h₁ := ProjectiveVectorScale.projectiveVectorPoint_homogeneous_mem_iff v hv _ a
      ((coordinateScaleGraded d).map_mem hq) x
    have h₂ := ProjectiveVectorScale.projectiveVectorPoint_homogeneous_mem_iff _ hw _ a hq x
    have h₃ := (congrArg (· = 0) (RingHom.congr_fun (eval_diagonal d v) q)).to_iff
    exact h₁.trans (h₃.trans h₂.symm)

#print axioms coefficientProjectiveMap_diagonal
#print axioms projectiveVectorPoint_diagonal

end

end MumfordUpstream.CubicAlgebraicAmbient
