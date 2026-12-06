import MumfordUpstream.NativeMarkedCubeProjector
import MumfordUpstream.NativeExteriorSurjectivity

/-! # The determinant comparison on the actual projected normalized cube -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM EmbeddingDecomposition.CM
open Mumford.AbelianProducts Mumford.AbelianPowerHodge Mumford.QuaternionTriple
open Mumford.QuaternionMatrixDescent
open Mumford.QuadraticSemilinearDescent
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {F K E : Type} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

private abbrev markedHodge (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

private abbrev σK : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev embLabels (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) : Fin 3 → Emb E := fun j => (τ j).restrictScalars ℚ

/-- The rational distinct-label normalized source and its marking map
are constructed together inside the actual cohomology of the
auxiliary product, with projected lifts of all eight positive words. -/
theorem exists_native_corestriction_on_normalized_cube
    (m : MarkedPeriod E) (B : CMKnownResults.CM.HodgeRealization (markedHodge m))
    {ε : TypeHodgeStructure.CMEmbeddingType K} (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (realLabels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, realLabels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (A : AbelianVariety) (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ]
      fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z))
    (n : ℕ) (hP : 5 + n = 2 * (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.complexDimension) :
    let P := (auxiliaryProduct B.abelianVariety R.abelianVariety).variety
    let S := auxiliaryFactor B.abelianVariety R.abelianVariety
    let d := nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e
    ∃ (D : Module.End ℚ (P.rationalCohomology 5))
      (f : P.rationalCohomology 5 →ₗ[ℚ] A.variety.rationalCohomology 1) (s : ℂ),
      s ≠ 0 ∧ Function.Surjective (f.comp (nativeWordImage 4 S D).subtype) ∧
      ∀ w : Word, ∃ u : Complexification (nativeWordImage 4 S D),
        ((nativeWordImage 4 S D).subtype.baseChange ℂ) u =
          (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
            (nativeH1ProductClass ℂ 4 S (fun j =>
              markedAuxiliarySlotFamily (markedHodge m) B (embLabels τ) ε R σK j
                (Fin.append w (fun _ : Fin 2 => 0) j))) ∧
        (f.comp (nativeWordImage 4 S D).subtype).baseChange ℂ u = s • d w := by
  let S := auxiliaryFactor B.abelianVariety R.abelianVariety
  let d := nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e
  have hEmb : Function.Injective (embLabels τ) := by
    intro j k he
    apply τ.injective
    ext x
    exact congrArg (fun f : Emb E => f x) he
  obtain ⟨D,hD⟩ := exists_native_marked_cube_lifts m B R (embLabels τ) hEmb σK
    (fun j a => (τ j).commutes a) n hP
  obtain ⟨f,hf,s,hs,hMark⟩ := exists_rational_nativeCorestriction_exteriorMap B R
    hK hE τ realLabels hLabels b hb z hz hn a ha hga A e
  let U := nativeWordImage 4 S D
  let fU := f.comp U.subtype
  have hF (w : Word) (u : Complexification U)
      (hu : U.subtype.baseChange ℂ u =
        (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
          (nativeH1ProductClass ℂ 4 S (fun j =>
            markedAuxiliarySlotFamily (markedHodge m) B (embLabels τ) ε R σK j
              (Fin.append w (fun _ : Fin 2 => 0) j)))) :
      fU.baseChange ℂ u = s • d w := by
    rw [show fU = f.comp U.subtype from rfl, LinearMap.baseChange_comp, LinearMap.comp_apply]
    refine (congrArg (f.baseChange ℂ) hu).trans ?_
    exact (exteriorComparison_nativeCubeAverage B R d (Module.finBasisOfFinrankEq K E hE) τ
      (fun i => τ i (algebraMap F E b)) (algebraMap K ℂ z) f hf _).trans (hMark w)
  have hsurj : Function.Surjective fU := surjective_of_nonzero_marked_basis fU d s hs fun w => by
    obtain ⟨u,hu⟩ := hD w
    exact ⟨u,hF w u hu⟩
  refine ⟨D,f,s,hs,hsurj,fun w => ?_⟩
  obtain ⟨u,hu⟩ := hD w
  exact ⟨u,hu,hF w u hu⟩

#print axioms exists_native_corestriction_on_normalized_cube

end

end Mumford.QuaternionHodgeStructure
