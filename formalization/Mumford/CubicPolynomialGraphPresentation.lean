import OAI.AlgebraicGeometry.Resolution.Blowups.PolynomialEtale
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The graph of simultaneous polynomial substitutions presents
the source polynomial algebra over the target coordinates. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Algebra

noncomputable section
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency false

variable {K σ τ : Type*} [CommRing K]

abbrev PolynomialCoordinates (K σ : Type*) [CommRing K] := MvPolynomial σ K

abbrev PolynomialGraph (K σ τ : Type*) [CommRing K] := MvPolynomial τ (PolynomialCoordinates K σ)

def polynomialGraphInclusion : PolynomialCoordinates K τ →+* PolynomialGraph K σ τ :=
  MvPolynomial.map C

def polynomialGraphRelation (φ : PolynomialCoordinates K σ →ₐ[K] PolynomialCoordinates K τ)
    (i : σ) : PolynomialGraph K σ τ :=
  C (X i) - polynomialGraphInclusion (φ (X i))

def polynomialGraphEval (φ : PolynomialCoordinates K σ →ₐ[K] PolynomialCoordinates K τ) :
    PolynomialGraph K σ τ →+* PolynomialCoordinates K τ :=
  eval₂Hom φ.toRingHom X

theorem polynomialGraphEval_inclusion (φ : PolynomialCoordinates K σ →ₐ[K] PolynomialCoordinates K τ) :
    (polynomialGraphEval φ).comp polynomialGraphInclusion = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [polynomialGraphEval,polynomialGraphInclusion]
  · intro i
    simp [polynomialGraphEval,polynomialGraphInclusion]

theorem polynomialGraphEval_surjective (φ : PolynomialCoordinates K σ →ₐ[K] PolynomialCoordinates K τ) :
    Function.Surjective (polynomialGraphEval φ) :=
  fun x => ⟨polynomialGraphInclusion x,DFunLike.congr_fun (polynomialGraphEval_inclusion φ) x⟩

theorem polynomialGraphEval_ker (φ : PolynomialCoordinates K σ →ₐ[K] PolynomialCoordinates K τ) :
    Ideal.span (Set.range (polynomialGraphRelation φ)) = RingHom.ker (polynomialGraphEval φ) := by
  let I := Ideal.span (Set.range (polynomialGraphRelation φ))
  let q := Ideal.Quotient.mk I
  let j : PolynomialCoordinates K τ →+* (PolynomialGraph K σ τ ⧸ I) := q.comp polynomialGraphInclusion
  have hRel (i : σ) : q (C (X i)) = q (polynomialGraphInclusion (φ (X i))) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  have hComp : j.comp φ.toRingHom = q.comp C := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [j,polynomialGraphInclusion]
    · intro i
      exact (hRel i).symm
  have hAll : j.comp (polynomialGraphEval φ) = q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change j (eval₂Hom φ.toRingHom X (C r)) = q (C r)
      rw [eval₂Hom_C]
      exact DFunLike.congr_fun hComp r
    · intro i
      simp [j,polynomialGraphEval,polynomialGraphInclusion]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change polynomialGraphEval φ (polynomialGraphRelation φ i) = 0
    rw [polynomialGraphRelation,map_sub]
    have h := DFunLike.congr_fun (polynomialGraphEval_inclusion φ) (φ (X i))
    change polynomialGraphEval φ (polynomialGraphInclusion (φ (X i))) = φ (X i) at h
    rw [h]
    simp [polynomialGraphEval]
  · intro r hr
    have h := DFunLike.congr_fun hAll r
    change j (polynomialGraphEval φ r) = q r at h
    change polynomialGraphEval φ r = 0 at hr
    rw [hr,map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm

def polynomialGraphEvalAlg (φ : PolynomialCoordinates K σ →ₐ[K] PolynomialCoordinates K τ) :
    letI := φ.toRingHom.toAlgebra
    PolynomialGraph K σ τ →ₐ[PolynomialCoordinates K σ] PolynomialCoordinates K τ := by
  letI := φ.toRingHom.toAlgebra
  exact ⟨polynomialGraphEval φ,fun r => eval₂Hom_C _ _ _⟩

def polynomialGraphPresentation (e : σ ≃ τ) (φ : PolynomialCoordinates K σ →ₐ[K] PolynomialCoordinates K τ) :
    letI := φ.toRingHom.toAlgebra
    PreSubmersivePresentation (PolynomialCoordinates K σ) (PolynomialCoordinates K τ) τ σ := by
  letI := φ.toRingHom.toAlgebra
  exact {
    toGenerators := Generators.ofAlgHom (polynomialGraphEvalAlg φ) (polynomialGraphEval_surjective φ)
    relation := polynomialGraphRelation φ
    span_range_relation_eq_ker := by
      rw [Generators.ker_ofAlgHom]
      exact polynomialGraphEval_ker φ
    map := e
    map_inj := e.injective }

theorem polynomialGraphEval_derivative (φ : PolynomialCoordinates K σ →ₐ[K] PolynomialCoordinates K τ)
    (f : PolynomialCoordinates K τ) (i : τ) :
    polynomialGraphEval φ (pderiv i (polynomialGraphInclusion f)) = pderiv i f := by
  rw [polynomialGraphInclusion,pderiv_map]
  exact DFunLike.congr_fun (polynomialGraphEval_inclusion φ) (pderiv i f)

variable [Fintype σ] [DecidableEq σ]

theorem polynomialGraphPresentation_jacobian (e : σ ≃ τ)
    (φ : PolynomialCoordinates K σ →ₐ[K] PolynomialCoordinates K τ) :
    letI := φ.toRingHom.toAlgebra
    (polynomialGraphPresentation e φ).jacobian =
      (Matrix.of fun i j : σ => -pderiv (e i) (φ (X j))).det := by
  letI := φ.toRingHom.toAlgebra
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have hEval (f : PolynomialGraph K σ τ) :
      algebraMap (polynomialGraphPresentation e φ).Ring (PolynomialCoordinates K τ) f = polynomialGraphEval φ f := by
    rw [Generators.algebraMap_apply]
    change aeval ((polynomialGraphEvalAlg φ) ∘ X) f = _
    rw [← aeval_unique (polynomialGraphEvalAlg φ)]
    rfl
  rw [hEval,RingHom.map_det]
  congr 1
  ext i j : 1
  change polynomialGraphEval φ ((polynomialGraphPresentation e φ).jacobiMatrix i j) = _
  rw [PreSubmersivePresentation.jacobiMatrix_apply]
  change polynomialGraphEval φ (pderiv (e i) (polynomialGraphRelation φ j)) = _
  rw [polynomialGraphRelation,Derivation.map_sub,pderiv_C,zero_sub,map_neg,polynomialGraphEval_derivative]
  rfl

#print axioms polynomialGraphPresentation_jacobian

end
end Mumford.Cubic.Toric
