import MumfordUpstream.CubicSphereBoxHolomorphicDetection
import Mumford.CubicComplexWitness

/-! The ordinary local pole detected by the box survives the genuine
localization connecting map of the finite-chart pair. -/

namespace MumfordUpstream.CubicAnalyticJets

open CategoryTheory CategoryTheory.Limits Metric Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev E := Fin 5 → ℂ
private abbrev C := ModuleCat.of ℂ ℂ

private def sphereBoxCoordinateToNewtonRealLinear : E →ₗ[ℝ] (NewtonVariable → ℂ) where
  toFun := sphereBoxCoordinateToNewton
  map_add' x y := by funext i; cases i <;> rfl
  map_smul' a x := by funext i; cases i <;> rfl

/-- A neighbourhood ball in the Newton coordinate norm. -/
def correctedSphereBoxBall (ε : ℝ) : Set E :=
  sphereBoxCoordinateToNewton ⁻¹' ball (0 : NewtonVariable → ℂ) ε

/-- The complement of the actual finite polynomial inside that ball. -/
def correctedSphereBoxRemoved (F : MvPolynomial NewtonVariable ℂ) (ε : ℝ) :
    Set (correctedSphereBoxBall ε) :=
  {x | MvPolynomial.eval (sphereBoxCoordinateToNewton x.val) F ≠ 0}

def correctedSphereBoxComplementHomeomorphism (F : MvPolynomial NewtonVariable ℂ) (ε : ℝ) :
    sphereBoxDeletedBall F ε ≃ₜ ↥(correctedSphereBoxRemoved F ε) where
  toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The native degree-six relative class of the polynomial pole in the
actual corrected local chart. -/
def sphereBoxDoublePoleRelativeBettiClass (F N : MvPolynomial NewtonVariable ℂ) (ε : ℝ) :
    relativeSingularCohomology C (TopCat.of (correctedSphereBoxBall ε)) (correctedSphereBoxRemoved F ε) 6 :=
  relativeCohomologyConnecting C (TopCat.of (correctedSphereBoxBall ε)) (correctedSphereBoxRemoved F ε) 5
    (Functor.singularCohomologyPullback C
      (TopCat.isoOfHomeo (correctedSphereBoxComplementHomeomorphism F ε)).inv 5
      (sphereBoxDoublePoleBettiClass F N ε))

theorem sphereBoxDoublePoleRelativeBettiClass_ne_zero (F N : MvPolynomial NewtonVariable ℂ)
    (ε : ℝ) (hε : 0 < ε) (hClass : sphereBoxDoublePoleBettiClass F N ε ≠ 0) :
    sphereBoxDoublePoleRelativeBettiClass F N ε ≠ 0 := by
  let X := TopCat.of (correctedSphereBoxBall ε)
  let S := correctedSphereBoxRemoved F ε
  let e : TopCat.of (sphereBoxDeletedBall F ε) ≅ TopCat.of ↥S :=
    TopCat.isoOfHomeo (correctedSphereBoxComplementHomeomorphism F ε)
  let t := Functor.singularCohomologyPullback C e.inv 5
  let δ := relativeCohomologyConnecting C X S 5
  have hConvex : Convex ℝ (correctedSphereBoxBall ε) :=
    (convex_ball (0 : NewtonVariable → ℂ) ε).linear_preimage sphereBoxCoordinateToNewtonRealLinear
  have hNE : (correctedSphereBoxBall ε).Nonempty := by
    use 0
    change sphereBoxCoordinateToNewtonRealLinear 0 ∈ ball 0 ε
    rw [map_zero]
    exact mem_ball_self hε
  have hZero : IsZero (Basic.singularCohomology C X 5) :=
    Contractible.isZero_singularCohomology_of_convex C hConvex hNE 5 (by decide)
  haveI : Mono δ := (relativeCohomology_exact_subspace C X S 5).mono_g (hZero.eq_zero_of_src _)
  haveI : IsIso t := by
    change IsIso ((Functor.singularCohomologyFunctor C 5).map e.inv.op)
    infer_instance
  have ht : Function.Injective t := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hδ : Function.Injective δ := (ModuleCat.mono_iff_injective _).mp inferInstance
  intro h
  apply hClass
  apply ht
  rw [map_zero]
  apply hδ
  rw [map_zero]
  exact h

/-- The ordinary relative classes of the actual local polynomials in
the certified corrected charts detect a nonzero radial jet. -/
theorem movingFirstFacet_doublePole_relative_ne_zero
    (T : PlaneRows ℂ) (lam : ℂ)
    (h₀ : T.entries 0 2 ≠ 0) (h₁ : T.entries 1 2 ≠ 0)
    (hA : (coefficients T lam).a5Base ≠ 0)
    (hdet : sectionChartEvaluation T lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint T lam h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      let F := MvPolynomial.X NewtonVariable.z ^ 2 + MvPolynomial.rename branchToNewton
        (branchCorrection D (actualFramedBranchEquation T lam h₀ h₁ hA hdet j))
      ∀ ε : ℝ, 0 < ε → ∀ N : MvPolynomial NewtonVariable ℂ,
        N.coeff 0 = 0 → N.coeff (Finsupp.single .t 1) ≠ 0 →
          sphereBoxDoublePoleRelativeBettiClass F N ε ≠ 0 := by
  obtain ⟨D,h₃,hD,hClass⟩ :=
    movingFirstFacet_doublePole_betti_ne_zero T lam h₀ h₁ hA hdet hOpen j
  exact ⟨D,h₃,hD,fun ε hε N hN hJet =>
    sphereBoxDoublePoleRelativeBettiClass_ne_zero _ N ε hε (hClass ε hε N hN hJet)⟩

/-- At the original compact witness, both corrected affine singularities
have a verified ordinary relative Betti detection in the radial direction. -/
theorem witness_doublePole_relative_ne_zero (j : Fin 2) :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
      (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
        let F := MvPolynomial.X NewtonVariable.z ^ 2 + MvPolynomial.rename branchToNewton
          (branchCorrection D (actualFramedBranchEquation (witnessRows ℂ) 8 h₀ h₁ hA hdet j))
        ∀ ε : ℝ, 0 < ε → ∀ N : MvPolynomial NewtonVariable ℂ,
          N.coeff 0 = 0 → N.coeff (Finsupp.single .t 1) ≠ 0 →
            sphereBoxDoublePoleRelativeBettiClass F N ε ≠ 0 := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := witness_complex_mem_configurationNewtonOpen
  exact ⟨h₀,h₁,hA,hdet,movingFirstFacet_doublePole_relative_ne_zero
    (witnessRows ℂ) 8 h₀ h₁ hA hdet hOpen j⟩

#print axioms witness_doublePole_relative_ne_zero

end
end MumfordUpstream.CubicAnalyticJets
