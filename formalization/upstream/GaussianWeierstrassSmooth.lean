import MumfordUpstream.GaussianWeierstrassAffineOrbits
import Mathlib.RingTheory.Smooth.Basic

/-! Smoothness of the entire marked Gaussian Weierstrass chart. A square-zero
correction in the two elliptic coordinates suffices at every point. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Polynomial
open Mumford.Cubic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 5500

variable (p : IncidenceIndex → ℂ)

private abbrev R := WeierstrassBase
private abbrev B := WeierstrassOpenRing p

def coefficient : R :=
  incidenceProduct p * (MvPolynomial.X 3 ^ 3 * (MvPolynomial.X 3 - 1) ^ 3)

theorem equation_in_open :
    openRoot p ^ 2 = openBase p (MvPolynomial.X 4 ^ 3 + coefficient p * MvPolynomial.X 4) := by
  let u : R := MvPolynomial.X 4 ^ 3 + coefficient p * MvPolynomial.X 4
  have h : AdjoinRoot.mk (weierstrassEquation p) (X ^ 2 - C u) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  have he := congrArg (algebraMap (WeierstrassRing p) (B p)) h
  rw [map_pow] at he
  exact he

private theorem coefficient_eval_update {S : Type} [CommRing S] [Algebra ℂ S]
    (a : Fin 5 → S) (x : S) :
    MvPolynomial.aeval (Function.update a 4 x) (coefficient p) =
      MvPolynomial.aeval a (coefficient p) := by
  simp only [coefficient, incidenceProduct, incidence, map_mul, map_pow, map_sub, map_add,
    map_one, map_prod, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Function.update_of_ne (by decide : (0 : Fin 5) ≠ 4),
    Function.update_of_ne (by decide : (1 : Fin 5) ≠ 4),
    Function.update_of_ne (by decide : (2 : Fin 5) ≠ 4),
    Function.update_of_ne (by decide : (3 : Fin 5) ≠ 4)]

private theorem correctionEquation {S : Type} [CommRing S]
    (x y A e xInv half : S)
    (hE : e = y ^ 2 - (x ^ 3 + A * x))
    (hzero : e ^ 2 = 0)
    (hInv : x * xInv = 1)
    (hhalf : 2 * half = 1) :
    let r := half * xInv ^ 3
    (y + e * y * half * r) ^ 2 = (x + e * x * r) ^ 3 + A * (x + e * x * r) := by
  let r := half * xInv ^ 3
  let dx := e * x * r
  let dy := e * y * half * r
  change (y + dy) ^ 2 = (x + dx) ^ 3 + A * (x + dx)
  have hdx : dx ^ 2 = 0 := by
    dsimp only [dx]
    rw [mul_pow, mul_pow, hzero, zero_mul, zero_mul]
  have hdy : dy ^ 2 = 0 := by
    dsimp only [dy]
    rw [mul_pow, mul_pow, mul_pow, hzero, zero_mul, zero_mul, zero_mul]
  have hlin : (y + dy) ^ 2 - ((x + dx) ^ 3 + A * (x + dx)) =
      e + 2 * y * dy - (3 * x ^ 2 + A) * dx := by
    linear_combination hdy - (3 * x + dx) * hdx - hE
  have hdy' : 2 * y * dy = e * y ^ 2 * r := by
    dsimp only [dy]
    calc
      _ = (2 * half) * (e * y ^ 2 * r) := by ring
      _ = _ := by rw [hhalf, one_mul]
  have hInv' : x ^ 3 * xInv ^ 3 = 1 := by rw [← mul_pow, hInv, one_pow]
  have hr : 2 * x ^ 3 * r = 1 := by
    dsimp only [r]
    calc
      _ = (2 * half) * (x ^ 3 * xInv ^ 3) := by ring
      _ = _ := by rw [hhalf, hInv', one_mul]
  have hfin : e + e * y ^ 2 * r - (3 * x ^ 2 + A) * dx = 0 := by
    dsimp only [dx]
    linear_combination r * hzero - e * r * hE - e * hr
  exact sub_eq_zero.mp ((hlin.trans (by rw [hdy'])).trans hfin)

private theorem weierstrassOpenRing_formallySmooth : Algebra.FormallySmooth ℂ (B p) := by
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro S _ _ I hI f
  let Q := Ideal.Quotient.mkₐ ℂ I
  have hnil : IsNilpotent I := ⟨2, hI⟩
  have hQ : ∀ z : S ⧸ I, ∃ a, Q a = z := Ideal.Quotient.mk_surjective
  choose a ha using fun i : Fin 5 => hQ (f (openBase p (MvPolynomial.X i)))
  obtain ⟨y, hy⟩ := hQ (f (openRoot p))
  let x := a 4
  let A := MvPolynomial.aeval a (coefficient p)
  have haEval (d : R) : Q (MvPolynomial.aeval a d) = f (openBase p d) := by
    let q := Q.comp (MvPolynomial.aeval a)
    let b := f.comp ((Algebra.algHom ℂ (WeierstrassRing p) (B p)).comp
      (AdjoinRoot.ofAlgHom ℂ (weierstrassEquation p)))
    have he : q = b := MvPolynomial.algHom_ext fun i => by
      dsimp only [q, b, AlgHom.comp_apply]
      rw [MvPolynomial.aeval_X]
      exact ha i
    exact DFunLike.congr_fun he d
  have hX : IsUnit x := hnil.isUnit_quotient_mk_iff.mp (by
    change IsUnit (Q (a 4))
    rw [ha]
    exact ((weierstrassXUnit p).isUnit.map f))
  let e := y ^ 2 - (x ^ 3 + A * x)
  have heI : e ∈ I := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change Q e = 0
    dsimp only [e]
    rw [map_sub, map_pow, hy, sub_eq_zero]
    have hk := congrArg f (equation_in_open p)
    simp only [map_pow] at hk
    rw [← haEval] at hk
    simpa only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, x, A] using hk
  have hzero : e ^ 2 = 0 := by
    rw [← Ideal.mem_bot, ← hI]
    exact Ideal.pow_mem_pow heI 2
  let half : S := algebraMap ℂ S ((2 : ℂ)⁻¹)
  have hh : 2 * half = 1 := by
    change 2 * algebraMap ℂ S ((2 : ℂ)⁻¹) = 1
    rw [← map_ofNat (algebraMap ℂ S) 2, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  let xInv : S := ↑hX.unit⁻¹
  have hxInv : x * xInv = 1 := hX.mul_val_inv
  let r := half * xInv ^ 3
  let dx := e * x * r
  let dy := e * y * half * r
  let a' := Function.update a 4 (x + dx)
  have hdx : Q dx = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ heI))
  have hdy : Q dy = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ heI)))
  have ha' (i : Fin 5) : Q (a' i) = f (openBase p (MvPolynomial.X i)) := by
    by_cases hi : i = 4
    · subst i
      dsimp only [a']
      rw [Function.update_self, map_add, hdx, add_zero]
      exact ha 4
    · dsimp only [a']
      rw [Function.update_of_ne hi]
      exact ha i
  let b : R →ₐ[ℂ] S := MvPolynomial.aeval a'
  have hrel : (weierstrassEquation p).eval₂ b.toRingHom (y + dy) = 0 := by
    change ((X : R[X]) ^ 2 - C (MvPolynomial.X 4 ^ 3 + coefficient p * MvPolynomial.X 4)).eval₂
      b.toRingHom (y + dy) = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_add, map_pow, map_mul]
    change (y + dy) ^ 2 -
      (b (MvPolynomial.X 4) ^ 3 + b (coefficient p) * b (MvPolynomial.X 4)) = 0
    have hx' : b (MvPolynomial.X 4) = x + dx := by
      change MvPolynomial.aeval a' (MvPolynomial.X 4) = x + dx
      rw [MvPolynomial.aeval_X]
      exact Function.update_self 4 (x + dx) a
    have hA : b (coefficient p) = A := coefficient_eval_update p a (x + dx)
    rw [hx', hA, sub_eq_zero]
    exact correctionEquation x y A e xInv half rfl hzero hxInv hh
  let g : WeierstrassRing p →ₐ[ℂ] S := AdjoinRoot.liftAlgHom _ b (y + dy) hrel
  let j := Algebra.algHom ℂ (WeierstrassRing p) (B p)
  have hg : Q.comp g = f.comp j := by
    apply AlgHom.coe_ringHom_injective
    apply AdjoinRoot.ringHom_ext
    · let l := AdjoinRoot.ofAlgHom ℂ (weierstrassEquation p)
      change ((Q.comp g).comp l).toRingHom = ((f.comp j).comp l).toRingHom
      apply congrArg AlgHom.toRingHom
      apply MvPolynomial.algHom_ext
      intro i
      change Q ((AdjoinRoot.liftAlgHom (weierstrassEquation p) b (y + dy) hrel)
        (AdjoinRoot.of (weierstrassEquation p) (MvPolynomial.X i))) = _
      rw [AdjoinRoot.liftAlgHom_of]
      change Q (MvPolynomial.aeval a' (MvPolynomial.X i)) = _
      rw [MvPolynomial.aeval_X]
      exact ha' i
    · change Q (g (AdjoinRoot.root _)) = f (openRoot p)
      dsimp only [g]
      rw [AdjoinRoot.liftAlgHom_root, map_add, hy, hdy, add_zero]
  have hu : IsUnit (g (weierstrassDenominator p)) := hnil.isUnit_quotient_mk_iff.mp (by
    change IsUnit ((Q.comp g) (weierstrassDenominator p))
    rw [hg, AlgHom.comp_apply]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B p) (weierstrassDenominator p)).map f)
  let g' : B p →ₐ[ℂ] S := IsLocalization.Away.liftAlgHom _ hu
  refine ⟨g', ?_⟩
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (weierstrassDenominator p))
  apply RingHom.ext
  intro z
  change Q (g' (j z)) = f (j z)
  have heq : g' (j z) = g z := by
    change (IsLocalization.Away.liftAlgHom (weierstrassDenominator p) hu)
      (algebraMap (WeierstrassRing p) (B p) z) = g z
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  rw [heq]
  exact DFunLike.congr_fun hg z

/-- The native branch-free Weierstrass scheme is smooth over the
complex base, including the repeated-root locus. -/
theorem gaussianWeierstrassOpen_smooth : Smooth (affineSchemeOver ℂ (B p)).hom := by
  let : Algebra.FormallySmooth ℂ (B p) := weierstrassOpenRing_formallySmooth p
  let : Algebra.FinitePresentation (WeierstrassRing p) (B p) :=
    RingHom.finitePresentation_algebraMap.mp
      (RingHom.finitePresentation_holdsForLocalizationAway (B p) (weierstrassDenominator p))
  let : Algebra.FinitePresentation ℂ (B p) := Algebra.FinitePresentation.trans ℂ (WeierstrassRing p) (B p)
  let : Algebra.Smooth ℂ (B p) := ⟨inferInstance, inferInstance⟩
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ (B p))))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)

#print axioms gaussianWeierstrassOpen_smooth

end

end MumfordUpstream.GaussianWeierstrassScheme
