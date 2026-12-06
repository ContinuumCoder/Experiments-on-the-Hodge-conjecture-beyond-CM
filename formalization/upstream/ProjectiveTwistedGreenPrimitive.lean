import MumfordUpstream.ProjectiveClosedRotationCodifferential
import OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicClasses

/-! A Green primitive of a closed exact form may be chosen closed
also for the twisted exterior differential. -/

namespace MumfordUpstream.ProjectiveClosedRotationCodifferential

open OAI
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.HodgeTheory.Decomposition
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicClasses.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonic.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentLaplacian.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentRotation.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable (X : SmoothProjectivePresentation)
  [∀ c : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety c).analyticSpace]
  [∀ c : irreducibleComponents X.carrier, BorelSpace (X.componentVariety c).analyticSpace]

def componentTwistedDerivative (n : ℕ) : X.componentForms n →ₗ[ℂ] X.componentForms (n+1) :=
  (componentRotation X (n+1)).comp (X.componentExteriorDerivative n) -
    (X.componentExteriorDerivative n).comp (componentRotation X n)

theorem closed_of_laplacian_closed (n : ℕ) (g : X.componentForms (n+1))
    (h : X.componentExteriorDerivative (n+1) (componentPositiveLaplacian X n g) = 0) :
    X.componentExteriorDerivative (n+1) g = 0 := by
  funext c
  let V := X.componentVariety c
  have he : SmoothManifoldForm.d
      (SmoothManifoldForm.d (AdjointAlgebra.Constructions.projectiveCodifferential V n (g c)) +
        AdjointAlgebra.Constructions.projectiveCodifferential V (n+1) (SmoothManifoldForm.d (g c))) = 0 :=
    congrFun h c
  have hzero : AdjointAlgebra.Constructions.projectiveCodifferential V (n+1)
      (SmoothManifoldForm.d (g c)) = 0 := by
    apply AdjointAlgebra.Constructions.coexact_closed_eq_zero V (n+1) _ (SmoothManifoldForm.d (g c)) rfl
    rw [map_add,SmoothManifoldForm.d_squared,zero_add] at he
    exact he
  exact AdjointAlgebra.Constructions.exact_coclosed_eq_zero V (n+1) _ (g c) rfl hzero

theorem componentCodifferential_laplacian (n : ℕ) (a : X.componentForms (n+1+1)) :
    componentCodifferential X (n+1) (componentPositiveLaplacian X (n+1) a) =
      componentPositiveLaplacian X n (componentCodifferential X (n+1) a) := by
  funext c
  let V := X.componentVariety c
  let δ := AdjointAlgebra.Constructions.projectiveCodifferential V
  change δ (n+1) (SmoothManifoldForm.d (δ (n+1) (a c)) + δ (n+1+1) (SmoothManifoldForm.d (a c))) =
    SmoothManifoldForm.d (δ n (δ (n+1) (a c))) + δ (n+1) (SmoothManifoldForm.d (δ (n+1) (a c)))
  rw [map_add,AdjointAlgebra.Constructions.projectiveCodifferential_squared V (n+1),
    AdjointAlgebra.Constructions.projectiveCodifferential_squared V n,map_zero,add_zero,zero_add]

theorem exists_twistedClosedGreenPrimitive (n : ℕ) (f : X.componentClosedForms (n+1+1))
    (hf : X.closedFormBettiClass (n+1+1) f = 0)
    (hTwist : componentTwistedDerivative X (n+1+1) f.val = 0) :
    ∃ ω : X.componentForms (n+1),
      X.componentExteriorDerivative (n+1) ω = f.val ∧ componentTwistedDerivative X (n+1) ω = 0 ∧
      ∃ z, componentPositiveLaplacian X n z = ω := by
  let D := componentPositiveLaplacian X (n+1)
  let R := componentRotation X (n+1+1)
  let d := X.componentExteriorDerivative (n+1+1)
  let g₀ := componentSmoothGreen X (n+1) f.val
  let h := componentSmoothGreen X (n+1) g₀
  let g := D h
  have hcf : d f.val = 0 := funext ((X.mem_componentClosedForms_iff _ _).mp f.property)
  have hh : componentClosedHarmonicPart X (n+1) f = 0 := by
    apply componentHarmonicBettiClass_injective X (n+1)
    rw [componentClosedHarmonicPart_class,hf,map_zero]
  have hh' : componentSmoothHarmonicPart X (n+1) f.val = 0 := congrArg Subtype.val hh
  have hD₀ : D g₀ = f.val := by
    rw [show D g₀ = componentPositiveLaplacian X (n+1) (componentSmoothGreen X (n+1) f.val) from rfl,
      componentSmoothGreen_laplacian,hh',sub_zero]
  have hG : g = g₀ - componentSmoothHarmonicPart X (n+1) g₀ :=
    componentSmoothGreen_laplacian X (n+1) g₀
  have hD : D g = f.val := by
    rw [hG,map_sub,hD₀]
    exact sub_eq_self.mpr (componentSmoothHarmonicPart_harmonic X (n+1) g₀)
  have hg : d g = 0 := closed_of_laplacian_closed X (n+1) g (hD.symm ▸ hcf)
  have hD' : D (R g) = R f.val :=
    (componentPositiveLaplacian_rotation X (n+1) g).symm.trans (congrArg R hD)
  have hf' : d (R f.val) = 0 := by
    change (componentRotation X (n+1+1+1)) (d f.val) - d (R f.val) = 0 at hTwist
    rw [hcf,map_zero,zero_sub,neg_eq_zero] at hTwist
    exact hTwist
  have hg' : d (R g) = 0 := closed_of_laplacian_closed X (n+1) (R g) (hD'.symm ▸ hf')
  let δ := componentCodifferential X (n+1)
  let ω := δ g
  have hω : X.componentExteriorDerivative (n+1) ω = f.val := by
    change X.componentExteriorDerivative (n+1) ω + componentCodifferential X (n+1+1) (d g) = f.val at hD
    rwa [hg,map_zero,add_zero] at hD
  have hω' : X.componentExteriorDerivative (n+1) (δ (R g)) = R f.val := by
    change X.componentExteriorDerivative (n+1) (δ (R g)) +
      componentCodifferential X (n+1+1) (d (R g)) = R f.val at hD'
    rwa [hg',map_zero,add_zero] at hD'
  refine ⟨ω,hω,?_,⟨δ h,(componentCodifferential_laplacian X n h).symm⟩⟩
  change R (X.componentExteriorDerivative (n+1) ω) -
    X.componentExteriorDerivative (n+1) (componentRotation X (n+1) (δ g)) = 0
  rw [hω,componentExteriorDerivative_rotation_codifferential X n g hg]
  exact sub_eq_zero.mpr hω'.symm

#print axioms exists_twistedClosedGreenPrimitive

end
end MumfordUpstream.ProjectiveClosedRotationCodifferential
