import MumfordUpstream.ProjectiveTateLefschetzCup
import MumfordUpstream.ProjectiveRationalConnectedness
import MumfordUpstream.ProjectiveHardLefschetzSquare
import MumfordUpstream.ProjectiveOpenInteriorPairing
import MumfordUpstream.TateComplementPolarization
import OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe

/-! The primitive Hodge–Riemann relation polarizes the whole middle
cohomology of a fourfold with Tate second cohomology. -/

namespace Mumford.Betti

open Module
open MumfordUpstream.PureHodgeTransport MumfordUpstream.ProjectiveBettiPure
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.AbelianModuli
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ChernClasses
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev H₄ (W : Variety) := projectiveBettiPure W 4 (by decide)
private abbrev B (W : Variety) (hW : W.complexDimension = 4) :
    LinearMap.BilinForm ℚ (W.rationalCohomology 4) := pairingLinear W 4 4 (by rw [hW])

/-- The two forms used for middle restriction on a rationally
connected projective fourfold. -/
def RationallyConnectedFourfoldMiddlePolarization : Prop :=
  ∀ W : Variety, ∀ hW : W.complexDimension = 4, RationallyConnected W →
    Nonempty (PurePolarization (H₄ W)) ∧
      ∀ (i : ℕ × ℕ), i ≠ (2,2) → ∀ x ∈ (H₄ W).piece i.1 i.2, x ≠ 0 →
        LinearMap.BilinForm.baseChange ℂ (B W hW) x (conjugate (W.rationalCohomology 4) x) ≠ 0

theorem rationalBilinearForm_baseChange_smul {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : ℚ) (B : LinearMap.BilinForm ℚ V) (x y : ℂ ⊗[ℚ] V) :
    (a • B).baseChange ℂ x y = a • (B.baseChange ℂ x y) := by
  induction x using TensorProduct.inductionOn with
  | tmul c x =>
    induction y using TensorProduct.inductionOn with
    | tmul d y =>
      rw [LinearMap.BilinForm.baseChange_tmul,LinearMap.BilinForm.baseChange_tmul]
      change (a * B x y) • (c*d) = a • (B x y) • (c*d)
      exact mul_smul _ _ _
    | add y z hy hz => simp only [map_add,hy,hz,smul_add]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz,smul_add]

theorem rationalBilinearForm_baseChange_symmetric {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : LinearMap.BilinForm ℚ V) (hB : B.IsSymm) (x y : ℂ ⊗[ℚ] V) :
    B.baseChange ℂ x y = B.baseChange ℂ y x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add b c hb hc => simp only [map_add,LinearMap.add_apply,hb,hc]
    | tmul b y =>
      rw [LinearMap.BilinForm.baseChange_tmul,LinearMap.BilinForm.baseChange_tmul,
        hB.eq x y,mul_comm a b]

theorem projectiveTateLefschetzPolarization_of_primitive (W : Variety)
    (hW : W.complexDimension = 4) (hT : W.rationalHodgeClasses 1 = ⊤)
    (c : W.rationalCohomology 2)
    (hHL : Function.Bijective ((rationalLefschetzCup W c 4).comp (rationalLefschetzCup W c 2)))
    (scale : ℚ)
    (phase : ℕ × ℕ → ℂ) (hPhase : phase (2,2) = 1)
    (hPrimitive : ∀ (i : ℕ × ℕ) {x : ℂ ⊗[ℚ] W.rationalCohomology 4},
      x ∈ (H₄ W).piece i.1 i.2 →
      (rationalLefschetzCup W c 4).baseChange ℂ x = 0 →
      x ≠ 0 → 0 < (phase i *
        (scale • LinearMap.BilinForm.baseChange ℂ (B W hW) (conjugate (W.rationalCohomology 4) x) x)).re) :
    Nonempty (PurePolarization (H₄ W)) ∧
    ∀ (i : ℕ × ℕ), i ≠ (2,2) → ∀ x ∈ (H₄ W).piece i.1 i.2, x ≠ 0 →
      LinearMap.BilinForm.baseChange ℂ (B W hW) x (conjugate (W.rationalCohomology 4) x) ≠ 0 := by
  let e := rationalLefschetzCup W c 2
  let f := rationalLefschetzCup W c 4
  let C : LinearMap.BilinForm ℚ (W.rationalCohomology 4) := scale • B W hW
  obtain ⟨he,hf⟩ := projectiveFourfold_tateLefschetzCups W hW hT c
  obtain ⟨hSym,hND⟩ := projectiveMiddlePairing_symmetric_nondegenerate W hW
  have hCS : C.IsSymm := ⟨fun x y => congrArg (scale • ·) (hSym.eq x y)⟩
  have hAdj (i : ℕ × ℕ) (x y : ℂ ⊗[ℚ] W.rationalCohomology 4) :
      C.baseChange ℂ (pureProjector (H₄ W) i x) y =
        C.baseChange ℂ x (pureProjector (H₄ W) i.swap y) := by
    unfold C
    rw [rationalBilinearForm_baseChange_smul,rationalBilinearForm_baseChange_smul,
      projectiveMiddlePairing_projector_adjoint W hW]
  let _ : FiniteDimensional ℚ (W.rationalCohomology 6) := integralProjective_cohomology_finite W 6
  let b := Module.finBasis ℚ (W.rationalCohomology 6)
  refine ⟨⟨purePolarizationOfTateLefschetz b (H₄ W) C f phase e hHL he hf hCS
    hAdj hPhase ?_⟩,?_⟩
  · intro i x hx hP hne
    change 0 < (phase i * (scale • B W hW).baseChange ℂ (conjugate _ x) x).re
    rw [rationalBilinearForm_baseChange_smul]
    exact hPrimitive i hx hP hne
  · intro i hi x hx hne hz
    have hp := hPrimitive i hx (hf i hi x hx) hne
    rw [rationalBilinearForm_baseChange_symmetric _ hSym (conjugate _ x) x,
      hz,smul_zero,mul_zero,Complex.zero_re] at hp
    exact (lt_irrefl 0) hp

theorem projectiveFubiniStudy_rationalLefschetzSquare (W : Variety) (hW : W.complexDimension = 4) :
    Function.Bijective ((rationalLefschetzCup W (fubiniStudyClassQ W) 4).comp
      (rationalLefschetzCup W (fubiniStudyClassQ W) 2)) := by
  have hInj := leftFubiniStudyCupSquare_injective W hW
  change Function.Injective (leftCupSquareDegreeTwo (R := ℂ) (TopCat.of W.analyticSpace)
    ((W.deRhamBettiIso 2).hom (W.deRhamClass 2 (fubiniStudyClosedForm W)))) at hInj
  rw [fubiniStudyClassQ_comparison W] at hInj
  exact leftCupSquare_bijective_of_complex_injective W hW (fubiniStudyClassQ W) hInj

#print axioms projectiveTateLefschetzPolarization_of_primitive
#print axioms projectiveFubiniStudy_rationalLefschetzSquare

end
end Mumford.Betti
