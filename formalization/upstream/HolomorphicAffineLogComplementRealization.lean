import MumfordUpstream.AlgebraicAffineLogComplementRealization
import MumfordUpstream.SmoothLocalizationEvaluation
import MumfordUpstream.CubicWitnessNativeCrossingCochains
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.Factorization

/-! Affine logarithmic realization retains each holomorphic
degree before the integration comparison. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory KaehlerDifferential Module TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

variable {A B E M ι : Type}
  [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]

theorem holomorphicAwayEvaluation_contMDiff (s : A) [IsLocalization.Away s B]
    (φ : A →ₐ[ℂ] C(M,ℂ)) (hφ : ∀ a : A, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ (φ a))
    (hs : ∀ x, φ s x ≠ 0) (z : B) :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ (smoothAwayEvaluation s φ hs z) := by
  obtain ⟨n,a,h⟩ := IsLocalization.Away.surj s z
  let f := smoothAwayEvaluation (B := B) s φ hs
  have hEval (x : M) : f z x * (φ s x)^n = φ a x := by
    have hv := congrArg (fun y : B => f y x) h
    simpa only [f,map_mul,map_pow,smoothAwayEvaluation_algebraMap,
      ContinuousMap.mul_apply,ContinuousMap.pow_apply] using hv
  have heq : (f z : M → ℂ) = fun x => φ a x * ((φ s x)⁻¹)^n := by
    funext x
    rw [inv_pow, ← div_eq_mul_inv]
    exact (eq_div_iff (pow_ne_zero n (hs x))).mpr (hEval x)
  change ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ (f z : M → ℂ)
  rw [heq]
  exact (hφ a).mul (((hφ s).inv₀ hs).pow n)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℂ,E) ∞ M] [Fintype ι] [LinearOrder ι]

/-- The native logarithmic cochain has its actual holomorphic
realization in the same degree. -/
def nativeLogToHolomorphicComplement (b : Basis ι A Ω[A⁄ℂ]) (t : A) (ht : IsRegular t)
    (u : Bˣ) (hu : (u : B) = algebraMap A B t)
    (φ : B →ₐ[ℂ] C(M,ℂ))
    (hφ : ∀ a : B, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (hc : ∀ a : B, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ (φ a)) :
    nativePrincipalLogComplex b t ht ⟶ Holomorphic.DeRhamComplex.complex E M :=
  nativeLogToAlgebraicComplement b t ht u hu ≫
    Holomorphic.Factorization.Smooth.holomorphicCochainMap φ hφ hc

/-- The holomorphic and smooth images of the native logarithmic
cochain use the same punctured chart and algebraic fraction. -/
theorem nativeLogToHolomorphicComplement_factorization (b : Basis ι A Ω[A⁄ℂ]) (t : A) (ht : IsRegular t)
    (u : Bˣ) (hu : (u : B) = algebraMap A B t)
    (φ : B →ₐ[ℂ] C(M,ℂ))
    (hφ : ∀ a : B, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (hc : ∀ a : B, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ (φ a)) :
    nativeLogToHolomorphicComplement b t ht u hu φ hφ hc ≫
      Holomorphic.DeRhamComplex.inclusionCochainMap E M = nativeLogToSmoothComplement b t ht u hu φ hφ := by
  simp only [nativeLogToHolomorphicComplement, nativeLogToSmoothComplement,Category.assoc,
    Holomorphic.Factorization.Smooth.holomorphicCochainMap_factorization]

#print axioms holomorphicAwayEvaluation_contMDiff
#print axioms nativeLogToHolomorphicComplement_factorization

section Newton

open MvPolynomial MumfordUpstream.CubicAmbientTopology

private abbrev V := Fin 5 → ℂ

private theorem polynomialEvaluation_holomorphic (U : Opens V) (P : ChartPolynomials) :
    ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,ℂ) ∞ (smoothPolynomialEvaluation U P) := by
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
    have hi : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,ℂ) ∞ (fun x : V => x i) :=
      ((ContinuousLinearMap.proj (R := ℂ) i : V →L[ℂ] ℂ).contDiff).contMDiff
    have hFun : (smoothPolynomialEvaluation U (X i) : U → ℂ) =
        (fun x : V => x i) ∘ (Subtype.val : U → V) := by
      funext x
      simp only [smoothPolynomialEvaluation_apply, eval_X, Function.comp_apply]
    rw [hFun]
    exact hi.comp (contMDiff_subtype_val (I := 𝓘(ℂ,V)) (U := U))

private theorem newtonPivotEvaluation_contMDiff_complex (p : ChartPolynomials) (a : Localization.Away p) :
    ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,ℂ) ∞ (newtonPivotEvaluation p a) :=
  holomorphicAwayEvaluation_contMDiff p (smoothPolynomialEvaluation (newtonPivotBasicOpen p))
    (polynomialEvaluation_holomorphic _) _ a

private theorem newtonSecondaryEvaluation_contMDiff_complex
    (p : ChartPolynomials) (f : Localization.Away p) (a : Localization.Away f) :
    ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,ℂ) ∞ (newtonSecondaryEvaluation p f a) := by
  unfold newtonSecondaryEvaluation
  apply holomorphicAwayEvaluation_contMDiff
  intro r
  change ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,ℂ) ∞
    ((newtonPivotEvaluation p r : newtonPivotBasicOpen p → ℂ) ∘ Subtype.val)
  exact (newtonPivotEvaluation_contMDiff_complex p r).comp contMDiff_subtype_val

/-- Canonical evaluation on the actual punctured pointed Newton
chart is holomorphic in the original five complex coordinates. -/
theorem newtonCrossingEvaluation_contMDiff_complex {σ : Type} [Fintype σ]
    (p : ChartPolynomials) (f : Localization.Away p) (c : AffineCrossingData (Localization.Away f) σ)
    (a : c.crossingOpenRing) :
    ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,ℂ) ∞ (newtonCrossingEvaluation p f c a) := by
  unfold newtonCrossingEvaluation
  apply holomorphicAwayEvaluation_contMDiff
  intro r
  change ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,ℂ) ∞
    ((newtonSecondaryEvaluation p f r : newtonSecondaryBasicOpen p f → ℂ) ∘ Subtype.val)
  exact (newtonSecondaryEvaluation_contMDiff_complex p f r).comp contMDiff_subtype_val

#print axioms newtonCrossingEvaluation_contMDiff_complex

end Newton

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
