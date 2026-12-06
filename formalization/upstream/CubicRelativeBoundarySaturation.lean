import MumfordUpstream.CubicCertifiedRelativeToricAtlas
import Mumford.CubicWitnessNewtonStrictScheme
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Regularity of the exceptional boundary is detected on the actual complex specializations. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Mumford.Cubic.Toric
open scoped nonZeroDivisors

noncomputable section

set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A]
private abbrev P := MvPolynomial (Fin 5) A

private def zeroCoordinate (i : Fin 5) : P (A := A) →ₐ[A] P (A := A) :=
  aeval fun j => if i = j then 0 else X j

private theorem zeroCoordinate_eq_zero_iff (i : Fin 5) (g : P (A := A)) :
    zeroCoordinate i g = 0 ↔ X i ∣ g := by
  constructor
  · intro h
    let I : Ideal (P (A := A)) := Ideal.span {X i}
    let π : P (A := A) →+* (P (A := A) ⧸ I) := Ideal.Quotient.mk I
    have hI : π (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hMap : π.comp (zeroCoordinate i).toRingHom = π := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [zeroCoordinate]
      · intro j
        by_cases hj : i = j
        · subst j
          simp [zeroCoordinate,hI]
        · simp [zeroCoordinate,hj]
    have hπ : π g = 0 := (RingHom.congr_fun hMap g).symm.trans ((congrArg π h).trans (map_zero π))
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hπ)
  · rintro ⟨r,rfl⟩
    simp [zeroCoordinate]

private theorem zeroCoordinate_map (i : Fin 5) (e : A →+* ℂ) (F : P (A := A)) :
    (zeroCoordinate i F).map e = zeroCoordinate i (F.map e) := by
  have h : (MvPolynomial.map e).comp (zeroCoordinate (A := A) i).toRingHom =
      (zeroCoordinate (A := ℂ) i).toRingHom.comp (MvPolynomial.map e) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [zeroCoordinate]
    · intro j
      by_cases hj : i = j <;> simp [zeroCoordinate,hj]
  exact DFunLike.congr_fun h F

private theorem ambientCoordinate_mul_cancel (i : Fin 5) {a b : P (A := A)} (h : X i * a = X i * b) : a = b := by
  ext d
  have he := congrArg (fun f : P (A := A) => f.coeff (Finsupp.single i 1 + d)) h
  exact (coeff_X_mul d i a).symm.trans (he.trans (coeff_X_mul d i b))

/-- A boundary coordinate is regular modulo a relative equation if that
coordinate divides none of the specialized equations. -/
theorem certifiedStrictCoordinate_regular (i : Fin 5) (g : P (A := CertifiedFrameRing))
    (h : ∀ q : CertifiedCubicPlaneParameter, ¬ (X i : P (A := ℂ)) ∣ g.map (certifiedFrameEval q)) :
    IsRegular (Ideal.Quotient.mk (Ideal.span ({g} : Set (P (A := CertifiedFrameRing)))) (X i)) := by
  rw [isRegular_iff_mem_nonZeroDivisors]
  apply mem_nonZeroDivisors_iff_right.mpr
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hx
  obtain ⟨b,hb⟩ := hx
  have hEq : X i * a = g * b := (mul_comm (X i) a).trans hb
  let δ := zeroCoordinate (A := CertifiedFrameRing) i
  have hδX : δ (X i) = 0 := by simp [δ,zeroCoordinate]
  have hδ := congrArg δ hEq
  rw [map_mul,map_mul,hδX,zero_mul] at hδ
  have hz : δ b = 0 := by
    apply certifiedPolynomial_eq_of_specializations
    intro q
    rw [map_zero]
    have hq := congrArg (MvPolynomial.map (σ := Fin 5) (certifiedFrameEval q)) hδ
    rw [map_zero,map_mul] at hq
    have hne : (δ g).map (certifiedFrameEval q) ≠ 0 := by
      rw [show δ g = zeroCoordinate i g from rfl,zeroCoordinate_map]
      exact fun hzero => h q ((zeroCoordinate_eq_zero_iff i _).mp hzero)
    exact (mul_eq_zero.mp hq.symm).resolve_left hne
  obtain ⟨c,hc⟩ := (zeroCoordinate_eq_zero_iff i b).mp hz
  have ha : a = g*c := by
    apply ambientCoordinate_mul_cancel i
    rw [hEq,hc]
    ring
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨c,ha⟩)

def relativeExceptionalBoundaryEquation (a : Fin 29) : P (A := A) :=
  ∏ i ∈ chartExceptionalAxes a, X i

theorem certifiedStrictBoundary_regular (a : Fin 29) (g : P (A := CertifiedFrameRing))
    (h : ∀ i ∈ chartExceptionalAxes a, ∀ q : CertifiedCubicPlaneParameter,
      ¬ (X i : P (A := ℂ)) ∣ g.map (certifiedFrameEval q)) :
    IsRegular (Ideal.Quotient.mk (Ideal.span ({g} : Set (P (A := CertifiedFrameRing))))
      (relativeExceptionalBoundaryEquation a)) := by
  rw [relativeExceptionalBoundaryEquation,map_prod]
  exact IsRegular.prod (fun i hi => certifiedStrictCoordinate_regular i g (h i hi))

#print axioms certifiedStrictCoordinate_regular
#print axioms certifiedStrictBoundary_regular

end
end MumfordUpstream.CubicAmbientTopology
