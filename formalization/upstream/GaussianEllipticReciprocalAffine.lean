import MumfordUpstream.GaussianAuxiliaryAffinePoints
import MumfordUpstream.GaussianAuxiliaryInfinity
import MumfordUpstream.CyclicSimpleBranchUniformizer
import Mumford.GaussianCubicComparison
import Mumford.CyclicPeriodReciprocalField

/-! The first Gaussian auxiliary curve has the same affine equation in the reciprocal chart. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open Polynomial AlgebraicGeometry Mumford.Cubic Mumford.CyclicPeriodField
open OAI.PiExponent.CurveZeroPole
open MumfordUpstream.CyclicSimpleBranchUniformizer

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private abbrev K := RatFunc ℂ
private abbrev E := CurveField .E₀
private abbrev R := ℂ[X]
private abbrev t : K := RatFunc.X
private abbrev d : K := algebraMap R K (radicand .E₀)
private abbrev c : K := d / t ^ 4
private abbrev μ : K := (t ^ 2)⁻¹

private theorem d_formula : d = t ^ 3 + t := by
  change algebraMap R K (X * (X ^ 2 + 1)) = _
  simp only [map_mul, map_add, map_pow, map_one, RatFunc.algebraMap_X, t]
  ring

private theorem reciprocal_radical : reciprocalRatFunc d = c := by
  rw [show c = d / t ^ 4 from rfl, d_formula, map_add, map_pow]
  rw [show reciprocalRatFunc t = t⁻¹ from reciprocalRatFunc_X]
  field_simp [RatFunc.X_ne_zero]
  exact add_comm _ _

private theorem reciprocal_polynomial_associated :
    Associated ((fieldEquation .E₀).map reciprocalRatFunc.toRingHom) (X ^ 2 - C c) := by
  have hc : (fieldEquation .E₀).map reciprocalRatFunc.toRingHom = X ^ 2 - C c := by
    change (X ^ 2 - C d).map reciprocalRatFunc.toRingHom = _
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    change X ^ 2 - C (reciprocalRatFunc d) = _
    rw [reciprocal_radical]
  exact hc ▸ Associated.refl _

private theorem scale_relation : c = μ ^ 2 * d := by
  change d / t ^ 4 = (t ^ 2)⁻¹ ^ 2 * d
  rw [div_eq_mul_inv, inv_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 from rfl, mul_comm]

private def coefficientInversion : E ≃ₐ[ℂ] SquareRootAlgebra c :=
  AdjoinRoot.mapAlgEquiv reciprocalRatFunc (fieldEquation .E₀) _ reciprocal_polynomial_associated

private def rootScale : SquareRootAlgebra c ≃ₐ[K] E :=
  squareRootScaleEquiv c d μ (inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)) scale_relation

private theorem rootScale_root : rootScale (coveringRoot c) =
    algebraMap K E μ * GaussianAuxiliaryCurves.root .E₀ :=
  squareRootScaleEquiv_root c d μ (inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)) scale_relation

/-- The reciprocal elliptic coordinates give the native function-field
isomorphism with its finite coordinate model. -/
def ellipticReciprocalFieldEquiv : E ≃ₐ[ℂ] E := coefficientInversion.trans (rootScale.restrictScalars ℂ)

theorem ellipticReciprocalFieldEquiv_coeff (a : K) :
    ellipticReciprocalFieldEquiv (algebraMap K E a) = algebraMap K E (reciprocalRatFunc a) := by
  change rootScale (coefficientInversion (AdjoinRoot.of (fieldEquation .E₀) a)) = _
  have he : coefficientInversion (AdjoinRoot.of (fieldEquation .E₀) a) =
      AdjoinRoot.of (X ^ 2 - C c) (reciprocalRatFunc a) := by
    simp [coefficientInversion, AdjoinRoot.mapAlgEquiv]
  rw [he]
  exact rootScale.commutes (reciprocalRatFunc a)

theorem ellipticReciprocalFieldEquiv_parameter :
    ellipticReciprocalFieldEquiv (parameter .E₀) = (parameter .E₀)⁻¹ := by
  unfold parameter
  rw [ellipticReciprocalFieldEquiv_coeff, reciprocalRatFunc_X, map_inv₀]

theorem ellipticReciprocalFieldEquiv_root :
    ellipticReciprocalFieldEquiv (GaussianAuxiliaryCurves.root .E₀) = GaussianAuxiliaryCurves.root .E₀ / parameter .E₀ ^ 2 := by
  change rootScale (coefficientInversion (AdjoinRoot.root (fieldEquation .E₀))) = _
  have he : coefficientInversion (AdjoinRoot.root (fieldEquation .E₀)) = coveringRoot c := by
    simp [coefficientInversion, AdjoinRoot.mapAlgEquiv, coveringRoot]
  rw [he, rootScale_root]
  simp only [μ, div_eq_mul_inv, map_inv₀, map_pow, parameter]
  exact mul_comm _ _

private abbrev reciprocalAlgebra : Algebra R E := parameterPolynomialAlgebra (parameter .E₀)⁻¹
  (transcendental_inverse (parameter .E₀) (parameter_transcendental .E₀))

private theorem ellipticReciprocalFieldEquiv_base :
    ∀ a : R, ellipticReciprocalFieldEquiv (algebraMap R E a) =
      @algebraMap R E _ _ reciprocalAlgebra a := by
  have h : ellipticReciprocalFieldEquiv.toRingHom.comp (algebraMap R E) = @algebraMap R E _ _ reciprocalAlgebra := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R K E, RatFunc.algebraMap_C]
      change ellipticReciprocalFieldEquiv (algebraMap K E (RatFunc.C a)) =
        @algebraMap R E _ _ reciprocalAlgebra (C a)
      rw [show RatFunc.C a = algebraMap ℂ K a from rfl, ← IsScalarTower.algebraMap_apply ℂ K E,
        parameterPolynomialAlgebra_map, Polynomial.aeval_C]
      exact ellipticReciprocalFieldEquiv.commutes a
    · rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R K E, RatFunc.algebraMap_X]
      change ellipticReciprocalFieldEquiv (parameter .E₀) = @algebraMap R E _ _ reciprocalAlgebra X
      rw [parameterPolynomialAlgebra_map, Polynomial.aeval_X, ellipticReciprocalFieldEquiv_parameter]
  exact RingHom.congr_fun h

private def reciprocalClosureEquiv : integralClosure R E ≃+* AuxiliaryReciprocalRing .E₀ := by
  let A₀ : Algebra R E := inferInstance
  let A₁ : Algebra R E := reciprocalAlgebra
  let e : @AlgEquiv R E E _ _ _ A₀ A₁ :=
    @AlgEquiv.ofRingEquiv R E E _ _ _ A₀ A₁ ellipticReciprocalFieldEquiv.toRingEquiv ellipticReciprocalFieldEquiv_base
  exact (@AlgEquiv.mapIntegralClosure R E E _ _ _ A₀ A₁ e).toRingEquiv

/-- The actual reciprocal normalization is the same smooth affine elliptic
equation, with the parameter replaced by its inverse. -/
def ellipticReciprocalAffineEquiv : AffineRing .E₀ ≃+* AuxiliaryReciprocalRing .E₀ :=
  (affineIntegralClosureEquiv .E₀).toRingEquiv.trans reciprocalClosureEquiv

theorem ellipticReciprocalAffineEquiv_parameter :
    ellipticReciprocalAffineEquiv (finiteParameterCoordinate .E₀) = reciprocalCoordinate .E₀ := by
  apply Subtype.ext
  change ellipticReciprocalFieldEquiv (affineEmbedding .E₀ (algebraMap R (AffineRing .E₀) X)) = _
  rw [AlgHom.commutes]
  exact ellipticReciprocalFieldEquiv_base X

theorem ellipticReciprocalAffineEquiv_root :
    ellipticReciprocalAffineEquiv (finiteRootCoordinate .E₀) = ellipticInfinityRoot := by
  apply Subtype.ext
  change ellipticReciprocalFieldEquiv (affineEmbedding .E₀ (AdjoinRoot.mk (affinePolynomial .E₀) X)) =
    (ellipticInfinityRoot : E)
  rw [affineEmbedding_mk, map_X, AdjoinRoot.mk_X, ellipticInfinityRoot_val]
  exact ellipticReciprocalFieldEquiv_root

private theorem ellipticReciprocalOrigin_ideal (p : PrimeSpectrum (AuxiliaryReciprocalRing .E₀))
    (hp : reciprocalCoordinate .E₀ ∈ p.asIdeal) :
    p.asIdeal = Ideal.span {reciprocalCoordinate .E₀, ellipticInfinityRoot} := by
  let e := ellipticReciprocalAffineEquiv
  let q := p.asIdeal.comap e.toRingHom
  have hz : ellipticInfinityRoot ∈ p.asIdeal := by
    apply p.isPrime.mem_of_pow_mem 2
    rw [ellipticInfinityRoot_sq]
    exact p.asIdeal.mul_mem_right _ hp
  have hv : finiteParameterCoordinate .E₀ ∈ q := by
    change e (finiteParameterCoordinate .E₀) ∈ p.asIdeal
    rw [ellipticReciprocalAffineEquiv_parameter]
    exact hp
  have hy : finiteRootCoordinate .E₀ ∈ q := by
    change e (finiteRootCoordinate .E₀) ∈ p.asIdeal
    rw [ellipticReciprocalAffineEquiv_root]
    exact hz
  have hF : (radicand .E₀).eval 0 = 0 := by
    change ((X : ℂ[X]) * (X ^ 2 + 1)).eval 0 = 0
    simp
  let β := branchCharacter 2 (radicand .E₀) 0 (by decide) hF
  let J : Ideal (AffineRing .E₀) := RingHom.ker β.toRingHom
  have hβ : Function.Surjective β := fun z => ⟨algebraMap ℂ (AffineRing .E₀) z, β.commutes z⟩
  have hJ : J.IsMaximal := RingHom.ker_isMaximal_of_surjective β.toRingHom hβ
  have hJgen : J = Ideal.span {finiteParameterCoordinate .E₀, finiteRootCoordinate .E₀} := by
    have h := branchIdeal_eq_span 2 (radicand .E₀) 0 (by decide) hF
    have h₀ : parameterDifference 2 (radicand .E₀) 0 = finiteParameterCoordinate .E₀ := by
      unfold parameterDifference
      rw [map_zero, sub_zero]
      rfl
    rw [h₀] at h
    exact h
  have hQ : q ≠ ⊤ := Ideal.comap_ne_top _ p.isPrime.ne_top
  have heq : J = q := hJ.eq_of_le hQ (by
    rw [hJgen]
    apply Ideal.span_le.mpr
    rintro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hv
    · obtain rfl := Set.mem_singleton_iff.mp hw
      exact hy)
  rw [← Ideal.map_comap_of_surjective e.toRingHom e.surjective p.asIdeal, show p.asIdeal.comap e.toRingHom = q from rfl,
    ← heq, hJgen, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  rw [show e.toRingHom (finiteParameterCoordinate .E₀) = reciprocalCoordinate .E₀ from ellipticReciprocalAffineEquiv_parameter,
    show e.toRingHom (finiteRootCoordinate .E₀) = ellipticInfinityRoot from ellipticReciprocalAffineEquiv_root]

set_option backward.defeqAttrib.useBackward false in
set_option backward.isDefEq.respectTransparency true in
/-- At the reciprocal origin of (E_0), the actual root (y_0/x_0^2)
generates the local maximal ideal and (1/x_0) is its square times a unit. -/
theorem ellipticInfinityLocal_uniformizer (p : PrimeSpectrum (AuxiliaryReciprocalRing .E₀))
    (hp : reciprocalCoordinate .E₀ ∈ p.asIdeal) :
    let A := Localization.AtPrime p.asIdeal
    let q : AuxiliaryReciprocalRing .E₀ →+* A :=
      @algebraMap (AuxiliaryReciprocalRing .E₀) A _ _ OreLocalization.instAlgebra
    IsLocalRing.maximalIdeal A = Ideal.span {q ellipticInfinityRoot} ∧
      ∃ u : Aˣ, q (reciprocalCoordinate .E₀) = (q ellipticInfinityRoot) ^ 2 * (u : A) := by
  let A := Localization.AtPrime p.asIdeal
  let q : AuxiliaryReciprocalRing .E₀ →+* A :=
      @algebraMap (AuxiliaryReciprocalRing .E₀) A _ _ OreLocalization.instAlgebra
  let v := q (reciprocalCoordinate .E₀)
  let y := q ellipticInfinityRoot
  have hu : reciprocalCoordinate .E₀ ^ 2 + 1 ∉ p.asIdeal := by
    intro h
    have hv := p.asIdeal.pow_mem_of_mem hp 2 (by decide)
    have h₁ : 1 ∈ p.asIdeal := by simpa only [add_sub_cancel_left] using p.asIdeal.sub_mem h hv
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h₁)
  let q₁ : p.asIdeal.primeCompl := ⟨reciprocalCoordinate .E₀ ^ 2 + 1, hu⟩
  have hunit : IsUnit (v ^ 2 + 1) := by
    have h := IsLocalization.map_units A q₁
    change IsUnit (q (reciprocalCoordinate .E₀ ^ 2 + 1)) at h
    rw [q.map_add, q.map_pow, q.map_one] at h
    exact h
  let u := hunit.unit
  have hvalue : (u : A) = v ^ 2 + 1 := hunit.unit_spec
  have hrel : y ^ 2 = v * (v ^ 2 + 1) := by
    have h := congrArg (fun x : AuxiliaryReciprocalRing .E₀ => q x) ellipticInfinityRoot_sq
    change q (ellipticInfinityRoot ^ 2) =
      q (reciprocalCoordinate .E₀ * (reciprocalCoordinate .E₀ ^ 2 + 1)) at h
    rw [q.map_pow, q.map_mul, q.map_add, q.map_pow, q.map_one] at h
    exact h
  have hv : v = y ^ 2 * (↑u⁻¹ : A) := by rw [hrel, ← hvalue, mul_assoc, Units.mul_inv, mul_one]
  change IsLocalRing.maximalIdeal A = Ideal.span {y} ∧ _
  refine ⟨?_, ⟨u⁻¹, hv⟩⟩
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal]
  change p.asIdeal.map q = _
  rw [congrArg (Ideal.map q) (ellipticReciprocalOrigin_ideal p hp), Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  change Ideal.span {v, y} = Ideal.span {y}
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [hv]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self y) 2 (by decide))
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact Ideal.mem_span_singleton_self y
  · apply Ideal.span_le.mpr
    rintro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact Ideal.subset_span (by simp)

#print axioms ellipticReciprocalAffineEquiv_parameter
#print axioms ellipticReciprocalAffineEquiv_root
#print axioms ellipticInfinityLocal_uniformizer

end

end MumfordUpstream.GaussianAuxiliaryCurves
