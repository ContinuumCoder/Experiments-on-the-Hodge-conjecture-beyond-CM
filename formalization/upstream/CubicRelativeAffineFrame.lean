import MumfordUpstream.CubicCertifiedRelativeToric
import MumfordUpstream.CubicRelativeNewtonCenter
import Mumford.CubicAffinePolynomialFrame

/-! An affine matrix frame gives a polynomial automorphism over the certified parameter algebra. -/

namespace MumfordUpstream.CubicAmbientTopology

open Matrix MvPolynomial Mumford.Cubic.Toric

noncomputable section

set_option maxHeartbeats 3400000
set_option maxRecDepth 7000

private abbrev R := CertifiedFrameRing
private abbrev V (K : Type) := Fin 5 → K

private theorem matrix_map_mul_eq_one (e : R →+* ℂ) {A B : Matrix (Fin 5) (Fin 5) R}
    (h : A * B = 1) : A.map e * B.map e = 1 := by
  rw [← Matrix.map_mul,h,Matrix.map_one]
  all_goals first | exact map_zero e | exact map_one e

private def matrixLinearEquiv (A B : Matrix (Fin 5) (Fin 5) ℂ) (hAB : A * B = 1) (hBA : B * A = 1) :
    V ℂ ≃ₗ[ℂ] V ℂ where
  toFun := A.mulVec
  invFun := B.mulVec
  left_inv x := by rw [mulVec_mulVec,hBA,one_mulVec]
  right_inv x := by rw [mulVec_mulVec,hAB,one_mulVec]
  map_add' := mulVec_add A
  map_smul' := mulVec_smul A

def relativeAffineMatrixSubstitution (A : Matrix (Fin 5) (Fin 5) R) (p : V R) :
    RelativeNewtonCoordinates R →ₐ[R] RelativeNewtonCoordinates R :=
  aeval (fun i => C (p i) + ∑ j, C (A i j) * X j)

theorem relativeAffineMatrixSubstitution_X (A : Matrix (Fin 5) (Fin 5) R) (p : V R) (i : Fin 5) :
    relativeAffineMatrixSubstitution A p (X i) = C (p i) + ∑ j, C (A i j) * X j := by
  exact aeval_X _ i

private theorem relativeAffineMatrixSubstitution_map (e : R →+* ℂ)
    (A B : Matrix (Fin 5) (Fin 5) R) (hAB : A * B = 1) (hBA : B * A = 1) (p : V R)
    (F : RelativeNewtonCoordinates R) :
    (relativeAffineMatrixSubstitution A p F).map e =
      affineFrameSubstitution (matrixLinearEquiv (A.map e) (B.map e)
        (matrix_map_mul_eq_one e hAB) (matrix_map_mul_eq_one e hBA))
        (e ∘ p) (F.map e) := by
  let L := matrixLinearEquiv (A.map e) (B.map e)
    (matrix_map_mul_eq_one e hAB) (matrix_map_mul_eq_one e hBA)
  have h : (MvPolynomial.map e).comp (relativeAffineMatrixSubstitution A p).toRingHom =
      (affineFrameSubstitution L (e ∘ p)).toRingHom.comp (MvPolynomial.map e) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [relativeAffineMatrixSubstitution,affineFrameSubstitution]
    · intro i
      have hL (j : Fin 5) : L (Pi.single j 1) i = e (A i j) := by
        change (A.map e).mulVec (Pi.single j 1) i = _
        simp [mulVec,dotProduct,Pi.single_apply,mul_ite]
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        relativeAffineMatrixSubstitution,affineFrameSubstitution,aeval_X,map_X,map_add,map_mul,map_sum,map_C,
        Function.comp_apply, hL]
  exact RingHom.congr_fun h F

/-- Polynomial substitution by the given affine frame and its matrix
inverse are inverse over the whole certified algebra. -/
def relativeAffineMatrixEquiv (A B : Matrix (Fin 5) (Fin 5) R) (hAB : A * B = 1) (hBA : B * A = 1)
    (p : V R) : RelativeNewtonCoordinates R ≃ₐ[R] RelativeNewtonCoordinates R := by
  let q := -B.mulVec p
  have hq (e : R →+* ℂ) : e ∘ q = -(B.map e).mulVec (e ∘ p) := by
    funext i
    simp [q,mulVec,dotProduct,Pi.neg_apply,map_sum,Function.comp_apply]
  refine AlgEquiv.ofAlgHom (relativeAffineMatrixSubstitution A p) (relativeAffineMatrixSubstitution B q) ?_ ?_
  · apply AlgHom.ext
    intro F
    apply certifiedPolynomial_eq_of_specializations
    intro k
    let f := certifiedFrameEval k
    let L := matrixLinearEquiv (A.map f) (B.map f)
      (matrix_map_mul_eq_one f hAB) (matrix_map_mul_eq_one f hBA)
    change (relativeAffineMatrixSubstitution A p (relativeAffineMatrixSubstitution B q F)).map f = F.map f
    rw [relativeAffineMatrixSubstitution_map f A B hAB hBA p,
      relativeAffineMatrixSubstitution_map f B A hBA hAB q,hq]
    change affineFramePolynomialEquiv L (f ∘ p)
      ((affineFramePolynomialEquiv L (f ∘ p)).symm (F.map f)) = F.map f
    exact AlgEquiv.apply_symm_apply _ _
  · apply AlgHom.ext
    intro F
    apply certifiedPolynomial_eq_of_specializations
    intro k
    let f := certifiedFrameEval k
    let L := matrixLinearEquiv (A.map f) (B.map f)
      (matrix_map_mul_eq_one f hAB) (matrix_map_mul_eq_one f hBA)
    change (relativeAffineMatrixSubstitution B q (relativeAffineMatrixSubstitution A p F)).map f = F.map f
    rw [relativeAffineMatrixSubstitution_map f B A hBA hAB q,
      relativeAffineMatrixSubstitution_map f A B hAB hBA p,hq]
    change (affineFramePolynomialEquiv L (f ∘ p)).symm
      (affineFramePolynomialEquiv L (f ∘ p) (F.map f)) = F.map f
    exact AlgEquiv.symm_apply_apply _ _

theorem relativeAffineMatrixEquiv_origin (A B : Matrix (Fin 5) (Fin 5) R) (hAB : A * B = 1) (hBA : B * A = 1)
    (p : V R) : (eval 0).comp (relativeAffineMatrixEquiv A B hAB hBA p).toRingHom = eval p := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change eval 0 (relativeAffineMatrixSubstitution A p (C r)) = eval p (C r)
    simp [relativeAffineMatrixSubstitution]
  · intro i
    change eval 0 (relativeAffineMatrixSubstitution A p (X i)) = eval p (X i)
    simp [relativeAffineMatrixSubstitution]

/-- The affine polynomial automorphism of a complex fibre, with the
same specialized matrix and the same specialized origin. -/
def specializedAffineMatrixEquiv (e : R →+* ℂ) (A B : Matrix (Fin 5) (Fin 5) R)
    (hAB : A * B = 1) (hBA : B * A = 1) (p : V R) :
    RelativeNewtonCoordinates ℂ ≃ₐ[ℂ] RelativeNewtonCoordinates ℂ :=
  affineFramePolynomialEquiv
    (matrixLinearEquiv (A.map e) (B.map e) (matrix_map_mul_eq_one e hAB) (matrix_map_mul_eq_one e hBA)) (e ∘ p)

theorem relativeAffineMatrixEquiv_specializes (e : R →+* ℂ) (A B : Matrix (Fin 5) (Fin 5) R)
    (hAB : A * B = 1) (hBA : B * A = 1) (p : V R) :
    (MvPolynomial.map e).comp (relativeAffineMatrixEquiv A B hAB hBA p).toRingHom =
      (specializedAffineMatrixEquiv e A B hAB hBA p).toRingHom.comp (MvPolynomial.map e) := by
  apply RingHom.ext
  intro F
  exact relativeAffineMatrixSubstitution_map e A B hAB hBA p F

#print axioms relativeAffineMatrixEquiv
#print axioms relativeAffineMatrixEquiv_origin
#print axioms relativeAffineMatrixEquiv_specializes

end
end MumfordUpstream.CubicAmbientTopology
