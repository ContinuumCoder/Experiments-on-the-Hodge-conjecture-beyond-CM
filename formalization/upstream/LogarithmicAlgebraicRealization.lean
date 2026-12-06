import MumfordUpstream.LogarithmicEquationThom
import MumfordUpstream.RelativeRationalComplex
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.CochainMap

/-! The algebraic symbol (u^{-1}du) realizes to the actual logarithmic
form with the chosen meridian normalization. -/

namespace MumfordUpstream.LogarithmicMeridian

open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold
open CategoryTheory Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [CommRing A] [Algebra ℂ A]

private theorem evaluatedUnit_inverse_mul (φ : A →ₐ[ℂ] C(X,ℂ)) (u : Aˣ) (x : X) :
    φ (↑u⁻¹ : A) x * φ (u : A) x = 1 := by
  change (φ (↑u⁻¹ : A) * φ (u : A)) x = _
  rw [← map_mul,Units.inv_mul,map_one]
  rfl

/-- Evaluation of an invertible algebraic section in the actual
punctured plane, with its unit inverse evaluated in the same algebra. -/
def evaluatedUnit (φ : A →ₐ[ℂ] C(X,ℂ)) (u : Aˣ) (x : X) : puncturedPlane :=
  ⟨φ (u : A) x,fun h => zero_ne_one (by simpa only [h,mul_zero] using evaluatedUnit_inverse_mul φ u x)⟩

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem evaluatedUnit_contMDiff (φ : A →ₐ[ℂ] C(X,ℂ))
    (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a)) (u : Aˣ) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (evaluatedUnit φ u) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact hφ (u : A)

/-- The symbol used by the algebraic comparison map is the pullback
of the same smooth (dw/w) whose period was computed on the meridian. -/
theorem smoothFormMap_unitLogarithmic (φ : A →ₐ[ℂ] C(X,ℂ))
    (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a)) (u : Aˣ) :
    Smooth.CochainMap.smoothFormMap φ hφ 1
        (Algebraic.Forms.formSymbol A ![(↑u⁻¹ : A),(u : A)]) =
      Algebra.SmoothManifoldForm.pullback (evaluatedUnit φ u)
        (evaluatedUnit_contMDiff φ hφ u) logarithmicNormalForm := by
  rw [Smooth.CochainMap.smoothFormMap_one,Smooth.FormRealization.oneFormMap_symbol]
  let f := evaluatedUnit φ u
  let hf := evaluatedUnit_contMDiff φ hφ u
  let i := (Subtype.val : puncturedPlane → ℂ)
  let hi := contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (U := puncturedPlane) (n := ∞)
  let coord : Basic.SmoothForm ℂ 0 := Functions.SmoothFunction.toZeroForm ⟨id,by
    change ContDiff ℝ ∞ (id : ℂ → ℂ)
    exact contDiff_id⟩
  have hZero : Smooth.FormRealization.zeroFormMap φ hφ (u : A) =
      Algebra.SmoothManifoldForm.pullback (i ∘ f) (hi.comp hf) coord.toManifold := by
    apply Algebra.SmoothManifoldForm.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  have hD : Algebra.SmoothManifoldForm.d (Smooth.FormRealization.zeroFormMap φ hφ (u : A)) =
      Algebra.SmoothManifoldForm.pullback f hf
        (Algebra.SmoothManifoldForm.pullback i hi (Basic.SmoothForm.d coord).toManifold) := by
    rw [hZero,Algebra.SmoothManifoldForm.d_pullback,Basic.SmoothForm.toManifold_d,
      Algebra.SmoothManifoldForm.pullback_comp f hf i hi]
  change Algebra.SmoothManifoldForm.smulByFunction (φ (↑u⁻¹ : A)) (hφ _)
      (Algebra.SmoothManifoldForm.d (Smooth.FormRealization.zeroFormMap φ hφ (u : A))) =
    Algebra.SmoothManifoldForm.pullback f hf logarithmicNormalForm
  rw [hD]
  apply Algebra.SmoothManifoldForm.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  let W := Algebra.SmoothManifoldForm.pullback i hi (Basic.SmoothForm.d coord).toManifold
  let w (j : Fin 1) := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) f x (v j)
  change φ (↑u⁻¹ : A) x * W (f x) w = (f x).val⁻¹ * W (f x) w
  have hInv : φ (↑u⁻¹ : A) x = (f x).val⁻¹ := by
    have hx : (f x).val ≠ 0 := (f x).property
    have hMul : φ (↑u⁻¹ : A) x * (f x).val = 1 := evaluatedUnit_inverse_mul φ u x
    calc
      _ = (φ (↑u⁻¹ : A) x * (f x).val) * (f x).val⁻¹ := by
        rw [mul_assoc,mul_inv_cancel₀ hx,mul_one]
      _ = _ := by rw [hMul,one_mul]
  rw [hInv]

#print axioms smoothFormMap_unitLogarithmic

/-- When a regular equation is invertible on the chosen complement,
the realization of its normalized algebraic logarithmic symbol has the
complexified rational Thom class as its relative boundary, with the
same orientation as the meridian computation. -/
theorem algebraicUnitLogarithmic_complex_Thom_boundary
    (h : TopCat.of X ⟶ TopCat.of ℂ) (U : Opens X)
    (hU : Set.MapsTo h (U : Set X) ({0}ᶜ : Set ℂ))
    (hSmooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (logarithmicEquationRestriction h U hU))
    (φ : A →ₐ[ℂ] C(U,ℂ))
    (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a)) (u : Aˣ)
    (hEval : ∀ x : U, φ (u : A) x = h x.val) :
    ∃ form : ManifoldDeRham.manifoldClosedForms E U 1,
      form.val = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Smooth.CochainMap.smoothFormMap φ hφ 1
          (Algebraic.Forms.formSymbol A ![(↑u⁻¹ : A),(u : A)]) ∧
      RelativeSequence.relativeCohomologyConnecting (ModuleCat.of ℂ ℂ)
        (TopCat.of X) (U : Set X) 1 (smoothClosedFormBettiClass (E := E) (X := ↥U) 1 form) =
      rationalToComplexRelativeCohomology (TopCat.of X) (U : Set X) 2
        ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
          RelativeSequence.relativeSingularCohomologyMap (ModuleCat.of ℚ ℚ) h hU 2
            WindingResidue.Constructions.ExponentialCocycle.planeNormalClass) := by
  let f := logarithmicEquationRestriction h U hU
  have hEq : evaluatedUnit φ u = f := by
    funext x
    apply Subtype.ext
    exact hEval x
  have hPullAux (g : U → puncturedPlane)
      (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g) (eg : evaluatedUnit φ u = g) :
      Algebra.SmoothManifoldForm.pullback (evaluatedUnit φ u)
        (evaluatedUnit_contMDiff φ hφ u) logarithmicNormalForm =
      Algebra.SmoothManifoldForm.pullback g hg logarithmicNormalForm := by
    subst g
    rfl
  let form := ClosedPullback.manifoldClosedFormsPullback f hSmooth 1 normalizedLogarithmicForm
  refine ⟨form, ?_, ?_⟩
  · rw [smoothFormMap_unitLogarithmic φ hφ u,hPullAux f hSmooth hEq]
    apply Algebra.SmoothManifoldForm.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  · obtain ⟨a,ha,hBoundary⟩ := normalizedLogarithmicEquation_has_Thom_boundary h U hU hSmooth
    change RationalComplex.rationalToComplexCohomology (TopCat.of U) 1 a =
      smoothClosedFormBettiClass (E := E) (X := ↥U) 1 form at ha
    let Q := ModuleCat.of ℚ ℚ
    let C := ModuleCat.of ℂ ℂ
    let δ := RelativeSequence.relativeCohomologyConnecting C (TopCat.of X) (U : Set X) 1
    let c := rationalToComplexRelativeCohomology (TopCat.of X) (U : Set X) 2
    change RelativeSequence.relativeCohomologyConnecting Q (TopCat.of X) (U : Set X) 1 a =
      (-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
        RelativeSequence.relativeSingularCohomologyMap Q h hU 2
          WindingResidue.Constructions.ExponentialCocycle.planeNormalClass at hBoundary
    exact (congrArg δ ha.symm).trans
      ((rationalToComplexRelativeCohomology_connecting (TopCat.of X) (U : Set X) 1 a).symm.trans
        (congrArg c hBoundary))

#print axioms algebraicUnitLogarithmic_complex_Thom_boundary

end
end MumfordUpstream.LogarithmicMeridian
