import MumfordUpstream.LogarithmicMixedSymbolRealization
import MumfordUpstream.LogarithmicEquationProduct

/-! An invertible transition factor contributes a regular logarithmic
differential and leaves the relative logarithmic boundary unchanged. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Kunneth
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [CommRing A] [Algebra ℂ A]

/-- The literal closed logarithmic differential associated to an
invertible algebraic function. -/
def unitLogClosedForm (φ : A →ₐ[ℂ] C(X,ℂ))
    (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a)) (u : Aˣ) :
    ManifoldDeRham.manifoldClosedForms E X 1 :=
  ClosedPullback.manifoldClosedFormsPullback (evaluatedUnit φ u)
    (evaluatedUnit_contMDiff φ hφ u) 1 ⟨logarithmicNormalForm, logarithmicNormalForm_closed⟩

theorem unitLogClosedForm_val (φ : A →ₐ[ℂ] C(X,ℂ))
    (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a)) (u : Aˣ) :
    (unitLogClosedForm φ hφ u).val = Smooth.CochainMap.smoothFormMap φ hφ 1
      (Algebraic.Forms.formSymbol A ![(↑u⁻¹ : A),(u : A)]) :=
  (smoothFormMap_unitLogarithmic φ hφ u).symm

theorem unitLogClosedForm_mul (φ : A →ₐ[ℂ] C(X,ℂ))
    (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a)) (u v : Aˣ) :
    unitLogClosedForm φ hφ (u*v) = unitLogClosedForm φ hφ u + unitLogClosedForm φ hφ v := by
  apply Subtype.ext
  change (unitLogClosedForm φ hφ (u*v)).val =
    (unitLogClosedForm φ hφ u).val + (unitLogClosedForm φ hφ v).val
  rw [unitLogClosedForm_val, unitLogClosedForm_val, unitLogClosedForm_val,
    algebraicUnitLogarithmic_mul, map_add]

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem unitLogClosedForm_restrict (U : Opens X) (φ : A →ₐ[ℂ] C(X,ℂ))
    (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (ψ : B →ₐ[ℂ] C(U,ℂ)) (hψ : ∀ b : B, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (ψ b))
    (r : A →ₐ[ℂ] B) (hEval : ∀ a (x : U), ψ (r a) x = φ a x.val) (u : Aˣ) :
    unitLogClosedForm ψ hψ (Units.map r.toMonoidHom u) =
      ClosedPullback.manifoldClosedFormsPullback (Subtype.val : U → X)
        (contMDiff_subtype_val (U := U)) 1 (unitLogClosedForm φ hφ u) := by
  apply Subtype.ext
  rw [unitLogClosedForm_val, ClosedPullback.manifoldClosedFormsPullback_coe, unitLogClosedForm_val]
  have h := Smooth.CochainNaturality.smoothFormMap_naturality ψ hψ φ hφ r
    (Subtype.val : U → X) (contMDiff_subtype_val (U := U)) hEval 1
      (Algebraic.Forms.formSymbol A ![(↑u⁻¹ : A),(u : A)])
  rw [Algebraic.Forms.pullback_symbol] at h
  have hPair : r ∘ ![(↑u⁻¹ : A),(u : A)] =
      ![(↑(Units.map r.toMonoidHom u)⁻¹ : B),(↑(Units.map r.toMonoidHom u) : B)] := by
    funext i
    fin_cases i <;> rfl
  rw [hPair] at h
  exact h

/-- Multiplication by an invertible ambient transition function
does not change the relative Betti logarithmic boundary. -/
theorem unitLogClosedForm_relativeBoundary_mul_regular (U : Opens X)
    (φ : A →ₐ[ℂ] C(X,ℂ)) (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (ψ : B →ₐ[ℂ] C(U,ℂ)) (hψ : ∀ b : B, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (ψ b))
    (r : A →ₐ[ℂ] B) (hEval : ∀ a (x : U), ψ (r a) x = φ a x.val) (u : Aˣ) (v : Bˣ) :
    RelativeSequence.relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) (TopCat.of X) (U : Set X) 1
      (smoothClosedFormBettiClass (E := E) (X := ↥U) 1
        (unitLogClosedForm ψ hψ (v * Units.map r.toMonoidHom u))) =
    RelativeSequence.relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) (TopCat.of X) (U : Set X) 1
      (smoothClosedFormBettiClass (E := E) (X := ↥U) 1 (unitLogClosedForm ψ hψ v)) := by
  rw [unitLogClosedForm_mul, unitLogClosedForm_restrict U φ hφ ψ hψ r hEval u]
  exact complexConnecting_smoothClosedFormBettiClass_add_regular U 1
    (unitLogClosedForm ψ hψ v) (unitLogClosedForm φ hφ u)

#print axioms unitLogClosedForm_restrict
#print axioms unitLogClosedForm_relativeBoundary_mul_regular

/-- The same chart-independence holds after exterior multiplication
by any closed form extending across the normal divisor. -/
theorem unitLogClosedForm_relativeWedgeBoundary_mul_regular (U : Opens X)
    (φ : A →ₐ[ℂ] C(X,ℂ)) (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (ψ : B →ₐ[ℂ] C(U,ℂ)) (hψ : ∀ b : B, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (ψ b))
    (r : A →ₐ[ℂ] B) (hEval : ∀ a (x : U), ψ (r a) x = φ a x.val)
    (u : Aˣ) (v : Bˣ) (q : ℕ) (η : ManifoldDeRham.manifoldClosedForms E X q) :
    let restrict := ClosedPullback.manifoldClosedFormsPullback
      (Subtype.val : U → X) (contMDiff_subtype_val (U := U))
    let wedge := ClosedManifoldWedge.Constructions.closedManifoldWedge (p := 1) (q := q)
    RelativeSequence.relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) (TopCat.of X) (U : Set X) (1 + q)
      (smoothClosedFormBettiClass (E := E) (X := ↥U) (1 + q)
        (wedge (unitLogClosedForm ψ hψ (v * Units.map r.toMonoidHom u)) (restrict q η))) =
    RelativeSequence.relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) (TopCat.of X) (U : Set X) (1 + q)
      (smoothClosedFormBettiClass (E := E) (X := ↥U) (1 + q)
        (wedge (unitLogClosedForm ψ hψ v) (restrict q η))) := by
  intro restrict wedge
  let a := unitLogClosedForm ψ hψ v
  let b := unitLogClosedForm φ hφ u
  let ζ := ClosedManifoldWedge.Constructions.closedManifoldWedge b η
  have hWedge : wedge (a + restrict 1 b) (restrict q η) =
      wedge a (restrict q η) + restrict (1 + q) ζ := by
    apply Subtype.ext
    let w := ManifoldWedge.Constructions.manifoldWedge (p := 1) (q := q) (E := E) (M := ↥U)
    let j := (Subtype.val : U → X)
    let hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ j := contMDiff_subtype_val (U := U)
    let wX := ManifoldWedge.Constructions.manifoldWedge (p := 1) (q := q) (E := E) (M := X)
    change w (a.val + Algebra.SmoothManifoldForm.pullback j hj b.val)
          (Algebra.SmoothManifoldForm.pullback j hj η.val) =
      w a.val (Algebra.SmoothManifoldForm.pullback j hj η.val) +
        Algebra.SmoothManifoldForm.pullback j hj (wX b.val η.val)
    simp only [w, wX, Smooth.Wedge.manifoldWedge_add_left, Smooth.CochainNaturality.manifoldWedge_pullback]
  rw [unitLogClosedForm_mul, unitLogClosedForm_restrict U φ hφ ψ hψ r hEval u]
  let δ := RelativeSequence.relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) (TopCat.of X) (U : Set X) (1 + q)
  change δ (smoothClosedFormBettiClass (E := E) (X := ↥U) (1 + q)
      (wedge (a + restrict 1 b) (restrict q η))) = _
  rw [hWedge]
  exact complexConnecting_smoothClosedFormBettiClass_add_regular U (1 + q) (wedge a (restrict q η)) ζ

#print axioms unitLogClosedForm_relativeWedgeBoundary_mul_regular

end
end MumfordUpstream.LogarithmicMeridian
