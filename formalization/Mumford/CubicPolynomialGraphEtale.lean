import Mumford.CubicPolynomialGraphPresentation
import Mumford.CubicFiniteJetAutomorphism

/-! The graph Jacobian gives a native étale chart for the actual
polynomial coordinate correction, with the origin still present. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Algebra
open OAI.AlgebraicGeometry.Resolution.Blowups.PolynomialEtale

noncomputable section
set_option maxHeartbeats 6200000
set_option backward.isDefEq.respectTransparency false

variable {K σ τ : Type*} [CommRing K] [Fintype σ] [DecidableEq σ] [Fintype τ]

def polynomialGraphJacobian (e : σ ≃ τ) (φ : PolynomialCoordinates K σ →ₐ[K] PolynomialCoordinates K τ) :
    PolynomialCoordinates K τ :=
  (Matrix.of fun i j => -pderiv (e i) (φ (X j))).det

theorem polynomialGraphLocal_etale (e : σ ≃ τ) (φ : PolynomialCoordinates K σ →ₐ[K] PolynomialCoordinates K τ) :
    ((algebraMap (PolynomialCoordinates K τ) (Localization.Away (polynomialGraphJacobian e φ))).comp
      φ.toRingHom).Etale := by
  let R := PolynomialCoordinates K σ
  let S := PolynomialCoordinates K τ
  let d := polynomialGraphJacobian e φ
  let L := Localization.Away d
  letI : Algebra R S := φ.toRingHom.toAlgebra
  let P := polynomialGraphPresentation e φ
  have hDim : P.dimension = 0 := by
    simp [P,Presentation.dimension,Fintype.card_congr e]
  have hd : P.jacobian = d := polynomialGraphPresentation_jacobian e φ
  letI : IsLocalization.Away P.jacobian L := by
    rw [hd]
    infer_instance
  have hMap : algebraMap R L = (algebraMap S L).comp φ.toRingHom := by
    apply RingHom.ext
    intro x
    rw [IsScalarTower.algebraMap_apply R S L]
    rfl
  change ((algebraMap S L).comp φ.toRingHom).Etale
  rw [← hMap]
  exact (RingHom.etale_algebraMap (R := R) (S := L)).mpr
    (Construction.preSubmersive_etale_of_localization P hDim L)

theorem pderiv_at_origin_of_quadratic (P : MvPolynomial σ K)
    (hP : P ∈ (idealOfVars σ K)^2) (i : σ) :
    eval (0 : σ → K) (pderiv i P) = 0 := by
  rw [eval_zero]
  change (pderiv i P).coeff 0 = 0
  rw [coeff_pderiv,zero_add]
  have h := (mem_pow_idealOfVars_iff' 2 P).mp hP (Finsupp.single i 1)
    (by simp [Finsupp.degree_single])
  rw [h,zero_mul]

theorem quadraticGraphJacobian_at_origin (D : σ → MvPolynomial σ K)
    (hD : ∀ i, D i ∈ (idealOfVars σ K)^2) :
    eval (0 : σ → K) (polynomialGraphJacobian (Equiv.refl σ) (quadraticSubstitution D)) =
      (-1 : K) ^ Fintype.card σ := by
  unfold polynomialGraphJacobian
  rw [RingHom.map_det]
  have hMatrix : (eval (0 : σ → K)).mapMatrix
      (Matrix.of fun i j : σ => -pderiv ((Equiv.refl σ) i) ((quadraticSubstitution D) (X j))) =
        -(1 : Matrix σ σ K) := by
    ext i j : 1
    change eval (0 : σ → K) (-pderiv i ((quadraticSubstitution D) (X j))) = -((1 : Matrix σ σ K) i j)
    rw [quadraticSubstitution,aeval_X,Derivation.map_add,map_neg,map_add,pderiv_at_origin_of_quadratic _ (hD j),add_zero]
    by_cases h : i = j
    · subst j
      simp
    · simp [Matrix.one_apply,h,pderiv_X_of_ne (Ne.symm h)]
  rw [hMatrix,Matrix.det_neg,Matrix.det_one,mul_one]

theorem quadraticGraphJacobian_at_origin_ne_zero [Nontrivial K] (D : σ → MvPolynomial σ K)
    (hD : ∀ i, D i ∈ (idealOfVars σ K)^2) :
    eval (0 : σ → K) (polynomialGraphJacobian (Equiv.refl σ) (quadraticSubstitution D)) ≠ 0 :=
  (quadraticGraphJacobian_at_origin D hD).symm ▸ (isUnit_one.neg.pow _).ne_zero

#print axioms polynomialGraphLocal_etale
#print axioms quadraticGraphJacobian_at_origin_ne_zero

end
end Mumford.Cubic.Toric
