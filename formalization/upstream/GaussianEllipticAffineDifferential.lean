import MumfordUpstream.GaussianAuxiliaryAffine
import MumfordUpstream.CyclicGaussianRegularDifferential
import Mumford.TranscendentalDifferential

/-! The invariant one-form on the full smooth Weierstrass chart. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open Polynomial Algebra Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open scoped KaehlerDifferential nonZeroDivisors

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev A := AffineRing .E₀
private abbrev F := CurveField .E₀
private abbrev D := KaehlerDifferential.D ℂ A

def ellipticAffineX : A := algebraMap ℂ[X] A Polynomial.X
abbrev ellipticAffineY : A := AdjoinRoot.root (affinePolynomial .E₀)

private abbrev x := ellipticAffineX
private abbrev y := ellipticAffineY

theorem ellipticAffine_equation : y^2 = x^3 + x := by
  have h : AdjoinRoot.mk (affinePolynomial .E₀)
      (Polynomial.X^2 - C (radicand .E₀)) = 0 := AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at h
  rw [sub_eq_zero] at h
  rw [h]
  change algebraMap ℂ[X] A ((X : ℂ[X]) * (X^2+1)) = _
  rw [map_mul,map_add,map_pow,map_one]
  change x * (x^2+1) = x^3+x
  ring

private abbrev slope : A := 3*x^2+1
private def inverseFour : A := algebraMap ℂ A ((4 : ℂ)⁻¹)
private def coeffX : A := inverseFour * (-9*x*y)
private def coeffY : A := inverseFour * (4+6*x^2)

private theorem ellipticAffine_bezout : coeffX * (2*y) + coeffY * slope = 1 := by
  have hFour : -9*x*y*(2*y) + (4+6*x^2)*slope = (4 : A) := by
    dsimp only [slope]
    linear_combination -18*x * ellipticAffine_equation
  calc
    coeffX * (2*y) + coeffY * slope =
        inverseFour * (-9*x*y*(2*y) + (4+6*x^2)*slope) := by
          unfold coeffX coeffY
          ring
    _ = 1 := by
      rw [hFour,inverseFour,← map_ofNat (algebraMap ℂ A) 4,
        ← map_mul,inv_mul_cancel₀ (by norm_num : (4 : ℂ) ≠ 0),map_one]

private theorem ellipticAffine_differential_relation : (2*y) • D y = slope • D x := by
  have h (a : A) (n : ℕ) : D (a^n) = ((n : A)*a^(n-1)) • D a := by
    rw [Derivation.leibniz_pow,← Nat.cast_smul_eq_nsmul A,smul_smul]
  have e := congrArg D ellipticAffine_equation
  rw [h,map_add,h] at e
  simpa only [Nat.reduceSub,pow_one,Nat.cast_ofNat,add_smul,one_smul] using e

/-- The Weierstrass differential is regular even at the three finite
ramification points. At the generic point it is dx/(2y). -/
def ellipticAffineDifferential : Ω[A⁄ℂ] := coeffX • D x + coeffY • D y

theorem ellipticAffineDifferential_mul_y : (2*y) • ellipticAffineDifferential = D x := by
  rw [ellipticAffineDifferential,smul_add,smul_smul,smul_smul,
    mul_comm (2*y) coeffY,← smul_smul coeffY (2*y),ellipticAffine_differential_relation,
    smul_smul,mul_comm (2*y) coeffX,← add_smul,ellipticAffine_bezout,one_smul]

theorem ellipticAffineDifferential_mul_slope : slope • ellipticAffineDifferential = D y := by
  rw [ellipticAffineDifferential,smul_add,smul_smul,smul_smul,
    mul_comm slope coeffX,← smul_smul coeffX slope,← ellipticAffine_differential_relation,
    smul_smul,mul_comm slope coeffY,← add_smul,ellipticAffine_bezout,one_smul]

private theorem ellipticAffine_gen_span :
    Submodule.span A {ellipticAffineDifferential} = ⊤ := by
  let W := Submodule.span A {ellipticAffineDifferential}
  have hW : ellipticAffineDifferential ∈ W := Submodule.subset_span (Set.mem_singleton _)
  have hx : D x ∈ W := ellipticAffineDifferential_mul_y ▸ W.smul_mem _ hW
  have hy : D y ∈ W := ellipticAffineDifferential_mul_slope ▸ W.smul_mem _ hW
  have hscalar (a : ℂ) : D (algebraMap ℂ A a) ∈ W := by
    rw [Derivation.map_algebraMap]; exact W.zero_mem
  have hmul {u v : A} (hu : D u ∈ W) (hv : D v ∈ W) : D (u*v) ∈ W := by
    rw [Derivation.leibniz]
    exact W.add_mem (W.smul_mem _ hv) (W.smul_mem _ hu)
  have hpow {u : A} (hu : D u ∈ W) (n : ℕ) : D (u^n) ∈ W := by
    induction n with
    | zero => simpa only [pow_zero,map_one] using hscalar 1
    | succ n hn => rw [pow_succ]; exact hmul hn hu
  have hPoly (f : ℂ[X]) : D (algebraMap ℂ[X] A f) ∈ W := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add,map_add]
      exact W.add_mem hf hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      change D (algebraMap ℂ A a * x^n) ∈ W
      exact hmul (hscalar a) (hpow hx n)
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation ℂ A]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective a
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add,map_add]
    exact W.add_mem hf hg
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
    exact hmul (hPoly a) (hpow hy n)

private abbrev toField := (affineEmbedding .E₀).restrictScalars ℂ

theorem ellipticAffineX_toField : toField x = parameter .E₀ := by
  change affineEmbedding .E₀ (algebraMap ℂ[X] A X) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) F,
    RatFunc.algebraMap_X]
  rfl

theorem ellipticAffineDifferential_toField_ne_zero :
    kaehlerChartPullback toField ellipticAffineDifferential ≠ 0 := by
  have h := congrArg (kaehlerChartPullback toField) ellipticAffineDifferential_mul_y
  rw [kaehlerChartPullback_smul,kaehlerChartPullback_D,ellipticAffineX_toField] at h
  intro hz
  rw [hz,smul_zero] at h
  let : Algebra.EssFiniteType ℂ[X] (RatFunc ℂ) :=
    Algebra.EssFiniteType.of_isLocalization _ (ℂ[X]⁰)
  let : Algebra.EssFiniteType ℂ (RatFunc ℂ) := Algebra.EssFiniteType.comp ℂ ℂ[X] (RatFunc ℂ)
  let : Algebra.EssFiniteType ℂ F := Algebra.EssFiniteType.comp ℂ (RatFunc ℂ) F
  exact parameter_transcendental .E₀ (Mumford.KaehlerDifferential.isAlgebraic_of_D_eq_zero _ h.symm)

/-- The differential is a basis on the entire finite affine chart. -/
def ellipticAffineDifferentialBasis : A ≃ₗ[A] Ω[A⁄ℂ] := by
  let L := LinearMap.toSpanSingleton A _ ellipticAffineDifferential
  apply LinearEquiv.ofBijective L
  refine ⟨(injective_iff_map_eq_zero L).mpr ?_,?_⟩
  · intro a ha
    change a • ellipticAffineDifferential = 0 at ha
    have h := congrArg (kaehlerChartPullback toField) ha
    rw [kaehlerChartPullback_smul] at h
    have hZero : kaehlerChartPullback toField (0 : Ω[A⁄ℂ]) = 0 := by
      simp [kaehlerChartPullback]
    rw [hZero] at h
    have h₀ := (smul_eq_zero.mp h).resolve_right ellipticAffineDifferential_toField_ne_zero
    exact affineEmbedding_injective .E₀ (h₀.trans (map_zero toField).symm)
  · intro ω
    have hw : ω ∈ Submodule.span A {ellipticAffineDifferential} := by rw [ellipticAffine_gen_span]; trivial
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨a,ha⟩

#print axioms ellipticAffineDifferential_mul_y
#print axioms ellipticAffineDifferentialBasis

end

end MumfordUpstream.GaussianAuxiliaryCurves
