import Mumford.CubicStrictOrbitCoordinateRing
import MumfordUpstream.CubicExceptionalOrbitDensity
import MumfordUpstream.CubicNewtonExceptionalCutSmooth
import Mumford.CubicBinomialOrbit
import Mathlib.RingTheory.Nullstellensatz
import OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjectiveDecomposition

/-! The dense Laurent orbit determines the reduced affine slice of
the strict exceptional divisor. -/

namespace MumfordUpstream.CubicExceptionalOrbitDensity

open MvPolynomial Mumford.Cubic Mumford.Cubic.Toric AlgebraicGeometry
open MumfordUpstream.CubicNewtonCoordinateCuts
open scoped Polynomial

noncomputable section

set_option maxHeartbeats 1800000

private theorem continuous_polynomialEvaluation (f : MvPolynomial (Fin 5) ℂ) :
    Continuous (fun y : Fin 5 → ℂ => eval y f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (continuous_const : Continuous (fun _ : Fin 5 → ℂ => c))
  | add p q hp hq =>
    have h : (fun y : Fin 5 → ℂ => eval y (p + q)) =
        (fun y : Fin 5 → ℂ => eval y p) + (fun y : Fin 5 → ℂ => eval y q) := by
      funext y
      rw [Pi.add_apply, map_add]
    rw [h]
    exact hp.add hq
  | mul_X p i hp =>
    have h : (fun y : Fin 5 → ℂ => eval y (p * X i)) =
        (fun y : Fin 5 → ℂ => eval y p) * (fun y : Fin 5 → ℂ => y i) := by
      funext y
      rw [Pi.mul_apply, map_mul,eval_X]
    rw [h]
    exact hp.mul (continuous_apply i)

/-- On the actual reduced coordinate cut, localization at the product
of the other coordinates is injective if the orbit is locally dense. -/
theorem strictBoundaryLocalization_injective (i : Fin 5) (P : MvPolynomial (Fin 5) ℂ)
    [IsReduced (MvPolynomial (Fin 5) ℂ ⧸ strictBoundaryIdeal i P)]
    (hDense : ∀ x : Fin 5 → ℂ, eval x P = 0 → x i = 0 →
      x ∈ closure {y : Fin 5 → ℂ | eval y P = 0 ∧ y i = 0 ∧ ∀ k ≠ i, y k ≠ 0}) :
    let R := MvPolynomial (Fin 5) ℂ ⧸ strictBoundaryIdeal i P
    let d : R := Ideal.Quotient.mk _ (strictBoundaryDenominator i)
    Function.Injective (algebraMap R (Localization.Away d)) := by
  intro R d
  let I := strictBoundaryIdeal i P
  let q := Ideal.Quotient.mk I
  let S := Localization.Away d
  let F := algebraMap R S
  apply (injective_iff_map_eq_zero (f := F)).mpr
  intro r hr
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective r
  have hr' : F (q g) = F 0 := hr.trans (map_zero F).symm
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers d) S).mp hr'
  have hpow : strictBoundaryDenominator i ^ n * g ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul,map_pow]
    exact hn.trans (mul_zero _)
  have hn' : g ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro x hx
    have hP : eval x P = 0 := hx P (Ideal.subset_span (by simp))
    have hi : x i = 0 := by
      have hi' : eval x (X i) = 0 := hx (X i) (Ideal.subset_span (by simp))
      exact (eval_X (f := x) i).symm.trans hi'
    have hClosed : IsClosed {y : Fin 5 → ℂ | eval y g = 0} :=
      isClosed_eq (continuous_polynomialEvaluation g) continuous_const
    change eval x g = 0
    apply closure_minimal _ hClosed (hDense x hP hi)
    rintro y ⟨hyP,hyi,hy⟩
    have hI : I ≤ RingHom.ker (eval y) := by
      apply Ideal.span_le.mpr
      rintro f (rfl | rfl)
      · change eval y (X i) = 0
        rw [eval_X]
        exact hyi
      · exact hyP
    have h := hI hpow
    change eval y (strictBoundaryDenominator i ^ n * g) = 0 at h
    rw [map_mul,map_pow] at h
    have hd : eval y (strictBoundaryDenominator i) ≠ 0 := by
      simp only [strictBoundaryDenominator,map_prod,eval_X]
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => hy j.val j.property)
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hd)
  obtain ⟨m,hm⟩ := Ideal.mem_radical_iff.mp hn'
  have he : (q g)^m = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
  exact isNilpotent_iff_eq_zero.mp ⟨m,he⟩

#print axioms strictBoundaryLocalization_injective

private theorem cutIdeal_singleton (i : Fin 5) (P : MvPolynomial (Fin 5) ℂ) :
    cutIdeal {i} P = strictBoundaryIdeal i P := by
  unfold cutIdeal strictBoundaryIdeal
  simp

/-- Every nonempty exceptional ray cut has the same rational function
field as its affine Laurent orbit. -/
theorem strictExceptionalBoundary_fractionField_of_orbit
    (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ j, d j) (a : Fin 29) (i : Fin 5)
    (he : i ∈ chartExceptionalAxes a)
    (hOrbit : IsDomain (StrictFacetOrbit a i (normalizedLocalPolynomial κ δ f + G)) ∧
      Nonempty (FractionRing (StrictFacetOrbit a i (normalizedLocalPolynomial κ δ f + G)) ≃+*
        FractionRing ParameterPolynomial)) :
    let F := normalizedLocalPolynomial κ δ f + G
    let R := MvPolynomial (Fin 5) ℂ ⧸ strictBoundaryIdeal i (strictPolynomial a F)
    IsDomain R ∧ Nonempty (FractionRing R ≃+* FractionRing ParameterPolynomial) := by
  intro F R
  let P := strictPolynomial a F
  let d : R := Ideal.Quotient.mk _ (strictBoundaryDenominator i)
  let A := Localization.Away d
  have hSmooth : Smooth (cutStructure {i} P) :=
    smooth_exceptionalCoordinateCut κ δ f hκ ht G hG a {i} i (Finset.mem_singleton_self _) he
  let : Smooth (cutStructure {i} P) := hSmooth
  have hReduced : _root_.IsReduced (cutRing {i} P) := by
    apply (affine_isReduced_iff (.of (cutRing {i} P))).mp
    exact OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjectiveDecomposition.smoothScheme_isReduced
      (cutStructure {i} P)
  let : _root_.IsReduced R := by
    change _root_.IsReduced (MvPolynomial (Fin 5) ℂ ⧸ strictBoundaryIdeal i P)
    rw [← cutIdeal_singleton]
    exact hReduced
  let e := strictChartOrbitRingEquiv a i F
  let : IsDomain (StrictFacetOrbit a i F) := hOrbit.1
  let : IsDomain A := e.injective.isDomain e.toRingHom
  have hi : Function.Injective (algebraMap R A) :=
    strictBoundaryLocalization_injective i P fun y hy hz =>
      strictOrbit_dense_at_exceptional_coordinate κ δ f hκ ht G hG a i y
        (monomialMap_eq_zero_of_exceptionalAxis a i he y hz) hy hz
  let : IsDomain R := hi.isDomain (algebraMap R A)
  have hd : d ≠ 0 := by
    intro h
    have hu := IsLocalization.Away.algebraMap_isUnit (S := A) d
    have hz : algebraMap R A d = 0 :=
      (congrArg (fun x : R => algebraMap R A x) h).trans (map_zero _)
    exact not_isUnit_zero (hz ▸ hu)
  let K := FractionRing R
  have hu : IsUnit (algebraMap R K d) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hd)
  let l := IsLocalization.Away.lift (S := A) (g := algebraMap R K) d hu
  letI : Algebra A K := l.toAlgebra
  have hl : l.comp (algebraMap R A) = algebraMap R K := IsLocalization.Away.lift_comp _ _
  let : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq' (by
    change algebraMap R K = l.comp (algebraMap R A)
    exact hl.symm)
  let : IsFractionRing A K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers d) A K
  obtain ⟨e'⟩ := hOrbit.2
  refine ⟨inferInstance, ⟨?_⟩⟩
  exact (IsLocalization.algEquiv (nonZeroDivisors A) K (FractionRing A)).toRingEquiv.trans
    ((IsFractionRing.ringEquivOfRingEquiv e).trans e')

#print axioms strictExceptionalBoundary_fractionField_of_orbit

end
end MumfordUpstream.CubicExceptionalOrbitDensity
