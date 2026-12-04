import MumfordUpstream.CubicSphereBoxCube
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
import OAI.AlgebraicTopology.Cohomology.Singular.Contractible

/-! Smooth cube detection in the actual degree-six relative Betti
group of a translated finite-chart ball. -/

namespace MumfordUpstream.CubicAnalyticJets

open CategoryTheory CategoryTheory.Limits HomologicalComplex Metric Set TopologicalSpace
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicCubeBettiDetection
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration

noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev C := ModuleCat.of ℂ ℂ

/-- The affine ball as a space, before removing the finite equation. -/
abbrev MovingBall (ε : ℝ) := ↥(ball (0 : Coordinates 5) ε)

/-- The open complement considered as a subset of the ball. -/
def movingBallRemoved (P : PlaneRows ℂ) (lam : ℂ) (j : Fin 2) (ε : ℝ) :
    Set (MovingBall ε) := {x | MvPolynomial.eval x.val (unframedMovingEquation P lam j) ≠ 0}

/-- The open complement and its description as the removed part of a
relative pair have identical topology. -/
def movingBallComplementHomeomorphism (P : PlaneRows ℂ) (lam : ℂ) (j : Fin 2) (ε : ℝ) :
    unframedMovingBallComplement P lam j ε ≃ₜ ↥(movingBallRemoved P lam j ε) where
  toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private abbrev D (P : PlaneRows ℂ) (lam : ℂ) (j : Fin 2) (ε : ℝ) :=
  ManifoldDeRham.manifoldDeRhamComplex (Coordinates 5) (unframedMovingBallComplement P lam j ε)

/-- Local integration into ordinary relative Betti cohomology, using
the connecting map for the actual finite chart pair. -/
def movingBallSmoothCohomologyToRelative (P : PlaneRows ℂ) (lam : ℂ) (j : Fin 2) (ε : ℝ) :
    (D P lam j ε).homology 5 ⟶
      relativeSingularCohomology C (TopCat.of (MovingBall ε)) (movingBallRemoved P lam j ε) 6 :=
  SimplexIntegrationCochain.smoothSimplexIntegrationCohomologyMap _ _ 5 ≫
    (GlobalSmoothComparison.manifoldSmoothCohomologyIso (Coordinates 5)
      (unframedMovingBallComplement P lam j ε) 5).inv ≫
    Functor.singularCohomologyPullback C (TopCat.isoOfHomeo (movingBallComplementHomeomorphism P lam j ε)).inv 5 ≫
    relativeCohomologyConnecting C (TopCat.of (MovingBall ε)) (movingBallRemoved P lam j ε) 5

/-- A nonzero integral on a cube with cancelling faces gives a nonzero class
in the actual degree-six Betti group of the finite chart pair. -/
theorem movingBallSmoothClassToRelative_ne_zero
    (P : PlaneRows ℂ) (lam : ℂ) (j : Fin 2) {ε : ℝ} (hε : 0 < ε)
    (σ : SmoothManifoldCube (Coordinates 5) (unframedMovingBallComplement P lam j ε) 5)
    (hFace : ∀ i : Fin 5, manifoldCubeFace σ i 1 = manifoldCubeFace σ i 0 ∨
      (IsDegenerateManifoldCube (manifoldCubeFace σ i 1) ∧
       IsDegenerateManifoldCube (manifoldCubeFace σ i 0)))
    (form : Representatives.cochainCocycles (D P lam j ε) 5)
    (hForm : manifoldCubeIntegration σ form.val ≠ 0) :
    movingBallSmoothCohomologyToRelative P lam j ε
      (Representatives.cochainClass (D P lam j ε) 5 form) ≠ 0 := by
  let Y := TopCat.of (MovingBall ε)
  let R := movingBallRemoved P lam j ε
  let e : TopCat.of (unframedMovingBallComplement P lam j ε) ≅ TopCat.of ↥R :=
    TopCat.isoOfHomeo (movingBallComplementHomeomorphism P lam j ε)
  let t := Functor.singularCohomologyPullback C e.inv 5
  let δ := relativeCohomologyConnecting C Y R 5
  have hZero : IsZero (Basic.singularCohomology C Y 5) :=
    Contractible.isZero_singularCohomology_of_convex C (convex_ball _ _)
      ⟨0,mem_ball_self hε⟩ 5 (by decide)
  haveI : Mono δ := (relativeCohomology_exact_subspace C Y R 5).mono_g (hZero.eq_zero_of_src _)
  haveI : IsIso t := by
    change IsIso ((Functor.singularCohomologyFunctor C 5).map e.inv.op)
    infer_instance
  have ht : Function.Injective t := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hδ : Function.Injective δ := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hne := cubeIntegration_singularClass_ne_zero (n := 4) σ hFace form hForm
  intro he
  apply hne
  apply ht
  rw [map_zero]
  apply hδ
  rw [map_zero]
  exact he

#print axioms movingBallSmoothClassToRelative_ne_zero

end
end MumfordUpstream.CubicAnalyticJets
