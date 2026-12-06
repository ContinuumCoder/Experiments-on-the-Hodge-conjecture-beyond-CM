import MumfordUpstream.LogarithmicMixedSymbolRealization
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! Evaluation of actual affine coordinate rings on the corresponding
smooth opens, and its compatibility with further localization. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff

local instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ x hx := by
    rw [contMDiffAt_iff_contDiffAt]
    exact contDiffAt_inv ℝ hx

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B]

private theorem continuousMap_isUnit_nonvanishing (s : C(M,ℂ))
    (hs : ∀ x, s x ≠ 0) : IsUnit s := by
  let v : C(M,ℂ) := ⟨fun x => (s x)⁻¹,s.continuous.inv₀ hs⟩
  refine ⟨Units.mkOfMulEqOne s v ?_,rfl⟩
  ext x
  exact mul_inv_cancel₀ (hs x)

/-- Regular functions of the affine localization evaluate on the
genuine open where its numerator equation is nonzero. -/
def smoothAwayEvaluation (s : A) [IsLocalization.Away s B]
    (φ : A →ₐ[ℂ] C(M,ℂ)) (hs : ∀ x, φ s x ≠ 0) : B →ₐ[ℂ] C(M,ℂ) :=
  IsLocalization.Away.liftAlgHom (S := B) s (continuousMap_isUnit_nonvanishing (φ s) hs)

@[simp] theorem smoothAwayEvaluation_algebraMap (s : A) [IsLocalization.Away s B]
    (φ : A →ₐ[ℂ] C(M,ℂ)) (hs : ∀ x, φ s x ≠ 0) (a : A) :
    smoothAwayEvaluation (B := B) s φ hs (algebraMap A B a) = φ a :=
  IsLocalization.Away.lift_eq s (continuousMap_isUnit_nonvanishing (φ s) hs) a

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem smoothAwayEvaluation_contMDiff (s : A) [IsLocalization.Away s B]
    (φ : A →ₐ[ℂ] C(M,ℂ)) (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (hs : ∀ x, φ s x ≠ 0) (z : B) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (smoothAwayEvaluation s φ hs z) := by
  obtain ⟨n,a,h⟩ := IsLocalization.Away.surj s z
  let f := smoothAwayEvaluation (B := B) s φ hs
  have hEval (x : M) : f z x * (φ s x)^n = φ a x := by
    have hv := congrArg (fun y : B => f y x) h
    simpa only [f, map_mul, map_pow, smoothAwayEvaluation_algebraMap,
      ContinuousMap.mul_apply, ContinuousMap.pow_apply] using hv
  have heq : (f z : M → ℂ) = fun x => φ a x * ((φ s x)⁻¹)^n := by
    funext x
    rw [inv_pow, ← div_eq_mul_inv]
    exact (eq_div_iff (pow_ne_zero n (hs x))).mpr (hEval x)
  change ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (f z : M → ℂ)
  rw [heq]
  exact (hφ a).mul (((hφ s).inv₀ hs).pow n)

/-- The evaluation square on localized coordinate rings follows
from evaluation of ordinary functions on the same overlap. -/
theorem smoothAwayEvaluation_naturality {M' A' B' : Type} [TopologicalSpace M']
    [CommRing A'] [Algebra ℂ A'] [CommRing B'] [Algebra ℂ B']
    [Algebra A' B'] [IsScalarTower ℂ A' B']
    (s : A) [IsLocalization.Away s B] (s' : A') [IsLocalization.Away s' B']
    (φ : A →ₐ[ℂ] C(M,ℂ)) (hs : ∀ y, φ s y ≠ 0)
    (ψ : A' →ₐ[ℂ] C(M',ℂ)) (hs' : ∀ y, ψ s' y ≠ 0)
    (r : A →ₐ[ℂ] A') (r' : B →ₐ[ℂ] B') (f : C(M',M))
    (hr : ∀ a, r' (algebraMap A B a) = algebraMap A' B' (r a))
    (hEval : ∀ a x, ψ (r a) x = φ a (f x))
    (z : B) (x : M') :
    smoothAwayEvaluation s' ψ hs' (r' z) x = smoothAwayEvaluation s φ hs z (f x) := by
  let l := (smoothAwayEvaluation (B := B') s' ψ hs').comp r'
  let k := (ContinuousMap.compRightAlgHom ℂ ℂ f).comp (smoothAwayEvaluation (B := B) s φ hs)
  have h : l.toRingHom = k.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    ext a x
    change smoothAwayEvaluation s' ψ hs' (r' (algebraMap A B a)) x =
      smoothAwayEvaluation s φ hs (algebraMap A B a) (f x)
    rw [hr, smoothAwayEvaluation_algebraMap, smoothAwayEvaluation_algebraMap]
    exact hEval a x
  exact congrArg (fun h' : B →+* C(M',ℂ) => h' z x) h

section Polynomial

open MvPolynomial

variable {ι : Type}

/-- Ordinary polynomial evaluation on an open of the actual complex
coordinate chart. -/
def smoothPolynomialEvaluation (U : Opens (ι → ℂ)) :
    MvPolynomial ι ℂ →ₐ[ℂ] C(↥U,ℂ) :=
  aeval (fun i => ⟨fun x : U => x.val i,(continuous_apply i).comp continuous_subtype_val⟩)

@[simp] theorem smoothPolynomialEvaluation_apply (U : Opens (ι → ℂ))
    (P : MvPolynomial ι ℂ) (x : U) :
    smoothPolynomialEvaluation U P x = eval x.val P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [smoothPolynomialEvaluation, aeval_C, eval_C]
    rfl
  | add P Q hP hQ =>
    simp only [map_add, ContinuousMap.add_apply, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, ContinuousMap.mul_apply, smoothPolynomialEvaluation, aeval_X,
      ContinuousMap.coe_mk, eval_X]
    exact congrArg (fun y : ℂ => y * x.val i) hP

theorem smoothPolynomialEvaluation_contMDiff [Fintype ι]
    (U : Opens (ι → ℂ)) (P : MvPolynomial ι ℂ) :
    ContMDiff 𝓘(ℝ,ι → ℂ) 𝓘(ℝ,ℂ) ∞ (smoothPolynomialEvaluation U P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hc : (smoothPolynomialEvaluation U (C a) : U → ℂ) = fun _ => a := by
      funext x
      rw [smoothPolynomialEvaluation_apply, eval_C]
    rw [hc]
    exact contMDiff_const
  | add P Q hP hQ =>
    rw [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    rw [map_mul]
    apply hP.mul
    have hi : ContMDiff 𝓘(ℝ,ι → ℂ) 𝓘(ℝ,ℂ) ∞ (fun x : ι → ℂ => x i) :=
      ((ContinuousLinearMap.proj (R := ℝ) i :
        (ι → ℂ) →L[ℝ] ℂ).contDiff).contMDiff
    have hFun : (smoothPolynomialEvaluation U (X i) : U → ℂ) =
        (fun x : ι → ℂ => x i) ∘ (Subtype.val : U → (ι → ℂ)) := by
      funext x
      simp only [smoothPolynomialEvaluation_apply, eval_X, Function.comp_apply]
    rw [hFun]
    exact hi.comp (contMDiff_subtype_val (I := 𝓘(ℝ,ι → ℂ)) (U := U))

#print axioms smoothAwayEvaluation_contMDiff
#print axioms smoothAwayEvaluation_naturality
#print axioms smoothPolynomialEvaluation_contMDiff

end Polynomial
end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
