import MumfordUpstream.MumfordNativeSplitGroup
import MumfordUpstream.QuaternionFiniteWordBasis
import MumfordUpstream.FiniteGaloisWordBasis

/-! # A finite Galois marking of the original Mumford period -/

namespace Mumford.MumfordSquare

open Module OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianPowerHodge Mumford.HodgeCircle Mumford.PowerTensorCoordinates
open Mumford.QuaternionMatrixDescent Mumford.QuadraticSemilinearDescent
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1

variable {F K E : Type*} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-- The marked quaternion period gives both the split basis and the
cubic labels over one finite Galois field. -/
theorem exists_native_finite_galois_basis
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (A : AbelianVariety)
    (e : H1 A ≃ₗ[ℚ] fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z))
    (b₀ : Basis FactorWord ℚ (H1 A)) :
    let d := nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e
    ∃ (L : FiniteGaloisIntermediateField ℚ (algebraicClosure ℚ ℂ)) (k : L →ₐ[ℚ] ℂ)
      (embeddings : Fin 3 ≃ (F →ₐ[ℚ] L)) (v : Basis FactorWord L (L ⊗[ℚ] H1 A)),
      (∀ i, labels i = k.comp (embeddings i)) ∧ ∀ w, extendCoefficients k (H1 A) (v w) = d w := by
  dsimp only
  let g := TraceForm.cmFieldConjugation K
  let J := cmNormalizedQuaternionTensor τ b z
  have hJ : Function.Involutive J := (cmNormalizedQuaternionTensor_comparison hK τ labels hLabels b hb z hz hn).1
  obtain ⟨L₀,hL₀,v₀,hv₀⟩ := exists_finite_quaternion_word_basis g J hJ hK a ha hga τ hE e b₀
  letI : FiniteDimensional ℚ L₀ := hL₀
  obtain ⟨L,k,embeddings,v,hEmb,hv⟩ := exists_finite_galois_basis_with_cubic_labels L₀ v₀ labels
  refine ⟨L,k,embeddings,v,fun i => (hEmb i).symm, fun w => ?_⟩
  exact (hv w).trans (hv₀ w)

#print axioms exists_native_finite_galois_basis

end

end Mumford.MumfordSquare
