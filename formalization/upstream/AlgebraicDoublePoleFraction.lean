import MumfordUpstream.AlgebraicAffineLogComplementRealization
import MumfordUpstream.AffineAnalyticResidueComparison

/-! A normalized double-pole numerator has a chart-independent
fraction on the actual affine complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B]

def nativeDoublePoleFraction (q : ℕ) (t : Bˣ) : (⋀[A]^q Ω[A⁄ℂ]) →ₗ[ℂ] (⋀[B]^q Ω[B⁄ℂ]) :=
  ((LinearMap.lsmul B (⋀[B]^q Ω[B⁄ℂ]) ((↑t⁻¹ : B)^2)).restrictScalars ℂ).comp
    ((coefficientExteriorMap ℂ A B q).restrictScalars ℂ)

theorem nativeDoublePoleFraction_restrict_changeEquation {C : Type} [CommRing C] [Algebra ℂ C]
    [Algebra A C] [Algebra B C] [IsScalarTower ℂ A C] [IsScalarTower ℂ B C] [IsScalarTower A B C]
    (q : ℕ) (u : Bˣ) (t : Cˣ) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    nativeDoublePoleFraction (A := A) q ((Units.map (algebraMap B C).toMonoidHom u)*t) w =
      nativeDoublePoleFraction (A := B) q t (((u⁻¹ : Bˣ).val^2) • coefficientExteriorMap ℂ A B q w) := by
  let U := Units.map (algebraMap B C).toMonoidHom u
  change ((↑(U*t)⁻¹ : C)^2) • coefficientExteriorMap ℂ A C q w =
    ((↑t⁻¹ : C)^2) • coefficientExteriorMap ℂ B C q (((u⁻¹ : Bˣ).val^2) • coefficientExteriorMap ℂ A B q w)
  rw [map_smul,coefficientExteriorMap_comp_apply]
  change _ = ((↑t⁻¹ : C)^2) • (algebraMap B C ((u⁻¹ : Bˣ).val^2)) • coefficientExteriorMap ℂ A C q w
  rw [map_pow,smul_smul]
  have h : algebraMap B C (u⁻¹ : Bˣ).val = (↑U⁻¹ : C) := rfl
  rw [h,mul_inv_rev,Units.val_mul,mul_pow]

section Evaluation

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (φ : B →ₐ[ℂ] C(M,ℂ)) (hφ : ∀ b : B, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ b))

theorem nativeDoublePoleFraction_smoothExteriorAt (q : ℕ) (t : Bˣ) (w : ⋀[A]^q Ω[A⁄ℂ])
    (x : M) (v : Fin q → TangentSpace 𝓘(ℝ,E) x) :
    smoothExteriorAt φ hφ q x v (nativeDoublePoleFraction q t w) =
      ((φ (↑t⁻¹ : B) x)^2) * smoothExteriorAt φ hφ q x v (coefficientExteriorMap ℂ A B q w) := by
  change smoothExteriorAt φ hφ q x v (((↑t⁻¹ : B)^2) • coefficientExteriorMap ℂ A B q w) = _
  rw [smoothExteriorAt_smul,map_pow,ContinuousMap.pow_apply]

#print axioms nativeDoublePoleFraction_smoothExteriorAt

end Evaluation

#print axioms nativeDoublePoleFraction_restrict_changeEquation

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
