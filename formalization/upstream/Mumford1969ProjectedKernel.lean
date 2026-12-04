import MumfordUpstream.Mumford1969CrossedGeometry
import MumfordUpstream.NativeCubicExteriorAlternation
import MumfordUpstream.DegreeFiveKernelProjector

/-! # The geometric exterior projector and the two exceptional cycles -/

namespace Mumford.MumfordSquare

open Module OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM EmbeddingDecomposition.CM
open Mumford.AbelianProducts Mumford.QuaternionHodgeStructure Mumford.GeometricCorrespondences
open Mumford.PowerTensorCoordinates (FactorWord)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]

private abbrev markedHodge (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

/-- A geometric correspondence acting on the projected positive words
gives the kernel required for the two actual exceptional cycles. The
projection is realized by a rational cycle on the same two varieties. -/
theorem hasPositiveMarkedKernel_of_cubeAverage (A : AbelianVariety)
    (hA : A.variety.complexDimension = 4) (m : MarkedPeriod E) (hK : finrank ℚ K = 2)
    (σ : K →ₐ[ℚ] ℂ) (labels : Fin 3 → Emb E)
    (d : Basis FactorWord ℂ (Complexification (A.variety.rationalCohomology 1)))
    (B : CMKnownResults.CM.HodgeRealization (markedHodge m))
    (R : CMKnownResults.CM.HodgeRealization (Mumford.QuadraticCompanion.chosenType hK σ).hodgeStructure)
    (F : Correspondence (auxiliaryProduct B.abelianVariety R.abelianVariety).variety A.variety 3 1)
    (s : ℂ) (hs : s ≠ 0)
    (hF : ∀ w : FactorWord, (F.realizedDegreeFive hA).baseChange ℂ
      ((nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
        (nativeH1ProductClass ℂ 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) (fun j =>
          markedAuxiliarySlotFamily (markedHodge m) B labels (Mumford.QuadraticCompanion.chosenType hK σ)
            R σ j (Fin.append w (fun _ : Fin 2 => 0) j))) ) = s • d w) :
    HasPositiveMarkedKernel A hA m hK σ labels d := by
  let x (w : FactorWord) := nativeH1ProductClass ℂ 4
    (auxiliaryFactor B.abelianVariety R.abelianVariety) (fun j =>
      markedAuxiliarySlotFamily (markedHodge m) B labels (Mumford.QuadraticCompanion.chosenType hK σ)
        R σ j (Fin.append w (fun _ : Fin 2 => 0) j))
  obtain ⟨T,hT⟩ := Mumford.Betti.exists_degreeFiveKernel_realizing_projected_words F hA
    (nativeCubePermutationMap B.abelianVariety R.abelianVariety) (fun _ => 1 / 6) x (fun w => s • d w) hF
  exact ⟨B,R,T,s,hs,hT⟩

#print axioms hasPositiveMarkedKernel_of_cubeAverage

/-- A supported correspondence agreeing with the comparison on the
rational normalized subspace yields the positive kernel on raw words.
This is the endpoint consumed by the square-cycle theorem. -/
theorem hasPositiveMarkedKernel_of_normalized_subspace (A : AbelianVariety)
    (hA : A.variety.complexDimension = 4) (m : MarkedPeriod E) (hK : finrank ℚ K = 2)
    (σ : K →ₐ[ℚ] ℂ) (labels : Fin 3 → Emb E)
    (d : Basis FactorWord ℂ (Complexification (A.variety.rationalCohomology 1)))
    (B : CMKnownResults.CM.HodgeRealization (markedHodge m))
    (R : CMKnownResults.CM.HodgeRealization (Mumford.QuadraticCompanion.chosenType hK σ).hodgeStructure)
    (U : Submodule ℚ ((auxiliaryProduct B.abelianVariety R.abelianVariety).variety.rationalCohomology 5))
    (f : U →ₗ[ℚ] A.variety.rationalCohomology 1)
    (F : Correspondence (auxiliaryProduct B.abelianVariety R.abelianVariety).variety A.variety 3 1)
    (hF : (F.realizedDegreeFive hA).comp U.subtype = f)
    (s : ℂ) (hs : s ≠ 0)
    (hword : ∀ w : FactorWord, ∃ x : Complexification U,
      U.subtype.baseChange ℂ x =
        (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
          (nativeH1ProductClass ℂ 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) (fun j =>
            markedAuxiliarySlotFamily (markedHodge m) B labels (Mumford.QuadraticCompanion.chosenType hK σ)
              R σ j (Fin.append w (fun _ : Fin 2 => 0) j))) ∧
      f.baseChange ℂ x = s • d w) :
    HasPositiveMarkedKernel A hA m hK σ labels d := by
  apply hasPositiveMarkedKernel_of_cubeAverage A hA m hK σ labels d B R F s hs
  intro w
  obtain ⟨x,hx,hy⟩ := hword w
  rw [← hx, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hF]
  exact hy

#print axioms hasPositiveMarkedKernel_of_normalized_subspace

end

end Mumford.MumfordSquare
