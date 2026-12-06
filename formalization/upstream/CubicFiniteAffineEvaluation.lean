import MumfordUpstream.CubicCompactAffineChart
import Mumford.CubicTangentParameterRing
import Mumford.CubicTangentDominance

/-! Evaluation in the native affine chart over the original finite
base coordinate and with the fibre coordinate `e = 1`. -/

namespace MumfordUpstream.CubicCompactAffineChart

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicDivisorCharts
open Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective.SpaceChart.MvPolynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {R : Type*} [CommRing R] [Algebra ℂ R]

def finiteAffineEvaluate (v : Fin 5 → R) : FibreChartPolynomial →ₐ[ℂ] R where
  toRingHom := MvPolynomial.eval₂Hom (Polynomial.aeval (v 0)).toRingHom (fun j => v j.val)
  commutes' a := by
    change MvPolynomial.eval₂Hom _ _ (C (Polynomial.C a)) = _
    rw [MvPolynomial.eval₂Hom_C]
    exact Polynomial.aeval_C _ _

theorem finiteAffineEvaluate_equation (A : CubicCoefficients ℂ) (v : Fin 5 → R) :
    finiteAffineEvaluate v (compactAffineEquationAt A false) =
      finiteEquation (A.map (algebraMap ℂ R)) (v 0) 1 (v 1) (v 2) (v 3) (v 4) := by
  let u := (finiteAffineEvaluate v).toRingHom
  let q := u.comp (dehomogenizeAux chartBase (0 : Fin 5))
  let i : ℂ →+* MvPolynomial (Fin 5) chartBase := MvPolynomial.C.comp Polynomial.C
  have hcoeff (a : ℂ) : q (i a) = algebraMap ℂ R a := by
    change finiteAffineEvaluate v (dehomogenizeAux chartBase 0 (C (Polynomial.C a))) = _
    rw [dehomogenizeAux_C]
    exact (finiteAffineEvaluate v).commutes a
  have hL (L : LinearCoefficients ℂ) : (L.map i).map q = L.map (algebraMap ℂ R) := by
    cases L
    simp only [LinearCoefficients.map,hcoeff]
  have hA : (A.map i).map q = A.map (algebraMap ℂ R) := by
    cases A
    simp only [CubicCoefficients.map,hL,hcoeff]
  change q (finiteEquation (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)) = _
  rw [map_finiteEquation,hA]
  simp [q,u,finiteAffineEvaluate,dehomogenizeAux_X_ne,
    show (1 : Fin 5) ≠ 0 by decide,show (2 : Fin 5) ≠ 0 by decide,
    show (3 : Fin 5) ≠ 0 by decide,show (4 : Fin 5) ≠ 0 by decide]

/-- Evaluate the quotient ring at a tuple on the finite cubic. -/
def finiteAffineCubicEvaluation (A : CubicCoefficients ℂ) (v : Fin 5 → R)
    (hv : finiteEquation (A.map (algebraMap ℂ R)) (v 0) 1 (v 1) (v 2) (v 3) (v 4) = 0) :
    CompactAffineRingAt A false →ₐ[ℂ] R :=
  Ideal.Quotient.liftₐ _ (finiteAffineEvaluate v) (by
    have h : Ideal.span {compactAffineEquationAt A false} ≤ RingHom.ker (finiteAffineEvaluate v).toRingHom :=
      Ideal.span_le.mpr (fun x hx => by
        rw [Set.mem_singleton_iff] at hx
        subst x
        exact (finiteAffineEvaluate_equation A v).trans hv)
    exact fun a ha => h ha)

def finiteAffineTangentEvaluation (A : CubicCoefficients ℂ) (ha : A.a6.f ≠ 0) :
    CompactAffineRingAt A false →ₐ[ℂ] TangentParameterRing A :=
  finiteAffineCubicEvaluation A (tangentParameterCoordinates A) (tangentParameterCoordinates_onCubic A ha)

/-- The five usual affine coordinates of the finite chart. -/
def finiteCubicCoordinate (A : CubicCoefficients ℂ) (j : Fin 5) : CompactAffineRingAt A false :=
  Ideal.Quotient.mk _ (j.cases (C Polynomial.X) (fun i => X ⟨i.succ,Fin.succ_ne_zero i⟩))

theorem finiteAffineCubicEvaluation_coordinate (A : CubicCoefficients ℂ) (v : Fin 5 → R)
    (hv : finiteEquation (A.map (algebraMap ℂ R)) (v 0) 1 (v 1) (v 2) (v 3) (v 4) = 0)
    (j : Fin 5) : finiteAffineCubicEvaluation A v hv (finiteCubicCoordinate A j) = v j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · change finiteAffineEvaluate v (C Polynomial.X) = v 0
    simp [finiteAffineEvaluate]
  · change finiteAffineEvaluate v (X ⟨i.succ,Fin.succ_ne_zero i⟩) = v i.succ
    simp [finiteAffineEvaluate]

theorem cubicCoefficients_map_self (A : CubicCoefficients ℂ) : A.map (algebraMap ℂ ℂ) = A := by
  have hL (L : LinearCoefficients ℂ) : L.map (algebraMap ℂ ℂ) = L := by cases L; simp [LinearCoefficients.map]
  cases A
  simp only [CubicCoefficients.map,hL,Algebra.algebraMap_self_apply]

private theorem finiteAffineCharacter_pullback (A : CubicCoefficients ℂ)
    (χ : CompactAffineRingAt A false →ₐ[ℂ] R) :
    χ.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {compactAffineEquationAt A false})) =
      finiteAffineEvaluate (fun i => χ (finiteCubicCoordinate A i)) := by
  apply AlgHom.coe_ringHom_injective
  apply MvPolynomial.ringHom_ext
  · intro p
    have hp : (χ.toRingHom.comp ((Ideal.Quotient.mk _).comp (C : chartBase →+* FibreChartPolynomial))) =
        (Polynomial.aeval (χ (finiteCubicCoordinate A 0))).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro a
        change χ (algebraMap ℂ (CompactAffineRingAt A false) a) =
          (Polynomial.aeval (χ (finiteCubicCoordinate A 0))) (Polynomial.C a)
        rw [χ.commutes,Polynomial.aeval_C]
      · exact (Polynomial.aeval_X _).symm
    change χ (Ideal.Quotient.mk _ (C p)) = _
    change χ (Ideal.Quotient.mk _ (C p)) =
      MvPolynomial.eval₂Hom (Polynomial.aeval (χ (finiteCubicCoordinate A 0))).toRingHom
        (fun j : FibreIndex => χ (finiteCubicCoordinate A j.val)) (C p)
    rw [MvPolynomial.eval₂Hom_C]
    exact DFunLike.congr_fun hp p
  · rintro ⟨i,hi⟩
    refine Fin.cases ?_ (fun j hj => ?_) i hi
    · intro h
      exact (h rfl).elim
    · change χ (Ideal.Quotient.mk _ (X ⟨j.succ,hj⟩)) =
        MvPolynomial.eval₂Hom (Polynomial.aeval (χ (finiteCubicCoordinate A 0))).toRingHom
          (fun k : FibreIndex => χ (finiteCubicCoordinate A k.val)) (X ⟨j.succ,hj⟩)
      rw [MvPolynomial.eval₂Hom_X']
      rfl

theorem finiteAffineCharacter_ext (A : CubicCoefficients ℂ)
    {χ ψ : CompactAffineRingAt A false →ₐ[ℂ] R}
    (h : ∀ i, χ (finiteCubicCoordinate A i) = ψ (finiteCubicCoordinate A i)) : χ = ψ := by
  have he : (fun i => χ (finiteCubicCoordinate A i)) = (fun i => ψ (finiteCubicCoordinate A i)) := funext h
  have hh := (finiteAffineCharacter_pullback A χ).trans
    ((congrArg (finiteAffineEvaluate (R := R)) he).trans (finiteAffineCharacter_pullback A ψ).symm)
  apply AlgHom.ext
  intro a
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun hh u

theorem finiteAffineCharacter_onCubic (A : CubicCoefficients ℂ) (χ : CompactAffineRingAt A false →ₐ[ℂ] ℂ) :
    let v := fun i => χ (finiteCubicCoordinate A i)
    finiteEquation A (v 0) 1 (v 1) (v 2) (v 3) (v 4) = 0 := by
  let v := fun i => χ (finiteCubicCoordinate A i)
  have hv := finiteAffineEvaluate_equation A v
  rw [cubicCoefficients_map_self] at hv
  have h := DFunLike.congr_fun (finiteAffineCharacter_pullback A χ) (compactAffineEquationAt A false)
  change χ (Ideal.Quotient.mk _ (compactAffineEquationAt A false)) = _ at h
  have hz : Ideal.Quotient.mk (Ideal.span {compactAffineEquationAt A false}) (compactAffineEquationAt A false) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [hz,map_zero,hv] at h
  exact h.symm

/-- The parametric morphism covers the principal open selected by the
resultant and the nonzero `b` and `z` coordinates. -/
theorem finiteAffineTangentEvaluation_hits (A : CubicCoefficients ℂ) (ha : A.a6.f ≠ 0)
    (χ : CompactAffineRingAt A false →ₐ[ℂ] ℂ)
    (hb : χ (finiteCubicCoordinate A 1) ≠ 0) (hz : χ (finiteCubicCoordinate A 4) ≠ 0)
    (hn : (tangentIncidencePolynomial A (χ (finiteCubicCoordinate A 0))
      (χ (finiteCubicCoordinate A 1)) (χ (finiteCubicCoordinate A 2)) (χ (finiteCubicCoordinate A 3))).coeff 2 ≠ 0)
    (hr : let v := fun i => χ (finiteCubicCoordinate A i)
      (tangentIncidencePolynomial A (v 0) (v 1) (v 2) (v 3)).resultant
        (tangentBPolynomial A (v 0) * tangentLeadingPolynomial A (v 0) (v 1) (v 2) (v 3) (v 4)) 2 5 ≠ 0) :
    ∃ ψ : TangentParameterRing A →ₐ[ℂ] ℂ, ψ.comp (finiteAffineTangentEvaluation A ha) = χ := by
  let v := fun i => χ (finiteCubicCoordinate A i)
  obtain ⟨t,r,w,hB,hγ,hs,hf,hx,hz'⟩ := exists_tangentThirdParameters A (v 0) (v 1) (v 2) (v 3) (v 4)
    ha hb (finiteAffineCharacter_onCubic A χ) hn hr
  obtain ⟨ψ,hψ⟩ := exists_tangentParameterCharacter A (v 0) t r w hB hγ (fun h => hz (hz'.symm.trans h))
  refine ⟨ψ,finiteAffineCharacter_ext A (fun i => ?_)⟩
  change ψ (finiteAffineCubicEvaluation A (tangentParameterCoordinates A)
    (tangentParameterCoordinates_onCubic A ha) (finiteCubicCoordinate A i)) = v i
  rw [finiteAffineCubicEvaluation_coordinate,hψ]
  fin_cases i
  · rfl
  · exact hs
  · exact hf
  · exact hx
  · exact hz'

#print axioms finiteAffineCubicEvaluation
#print axioms finiteAffineTangentEvaluation
#print axioms finiteAffineTangentEvaluation_hits

end
end MumfordUpstream.CubicCompactAffineChart
