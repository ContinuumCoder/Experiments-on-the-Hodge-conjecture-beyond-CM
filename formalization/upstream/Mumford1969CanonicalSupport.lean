import MumfordUpstream.CanonicalAuxiliaryKernel
import MumfordUpstream.NativeNormalizedCubeHodge
import MumfordUpstream.Mumford1969ProjectedKernel
import MumfordUpstream.MumfordNativePolarization

/-! # The classical square construction from the actual support curves -/

namespace Mumford.MumfordSquare

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology
open WeightOne.CM EmbeddingDecomposition.CM
open Mumford.AbelianProducts Mumford.AbelianPowerHodge Mumford.QuaternionTriple
open Mumford.QuaternionHodgeStructure Mumford.QuaternionMatrixDescent Mumford.QuadraticSemilinearDescent
open Mumford.HodgeCircle Mumford.Betti
open Mumford.PowerTensorCoordinates (factorwiseAction)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {F K E : Type} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

private abbrev σK : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev labels (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) : Fin 3 → Emb E := fun i => (τ i).restrictScalars ℚ
private abbrev markedHodge (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem
private abbrev ellipticHodge (hK : finrank ℚ K = 2) :=
  (Mumford.QuadraticCompanion.chosenType hK σK).hodgeStructure

/-- The cycle kernel consumed by the classical square theorem follows
from detection of the literal projected cube by actual algebraic curve
correspondences on the fivefold. -/
theorem exists_positiveMarkedKernel_of_detecting_curves
    {I : Type} [Fintype I] [DecidableEq I] {C : I → Variety} {X : Variety}
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (realLabels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, realLabels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (A : AbelianVariety)
    (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ]
      fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z))
    (m : MarkedPeriod E) (active : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hW : weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis
        (nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e))
        (oneFactorMatrix active M))
    (hm : m.active = labels τ active) (horient : ∀ i, m.orient (labels τ i) = true)
    (hplus : ∀ x ∈ m.holomorphicAt m.active, M.mulVec ![x.1,x.2] = Complex.I • ![x.1,x.2])
    (hminus : ∀ x ∈ m.antiholomorphicAt m.active, M.mulVec ![x.1,x.2] = -Complex.I • ![x.1,x.2])
    (B : CMKnownResults.CM.HodgeRealization (markedHodge m))
    (R : CMKnownResults.CM.HodgeRealization (ellipticHodge hK))
    (L : Fin 5 → Variety) (pr : ∀ i, X.toOver ⟶ (L i).toOver)
    (g : ∀ i, (L i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (D : Module.End ℚ ((auxiliaryProduct B.abelianVariety R.abelianVariety).variety.rationalCohomology 5))
    (hSpan : ((nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D).subtype.baseChange ℂ).range =
      Submodule.span ℂ (Set.range fun ow : Bool × Word => projectedOrientedWord B R τ ow.1 ow.2))
    (hSupport : Function.Injective ((sumTranspose Z).comp
      ((pullback (auxiliaryComparison L pr B.abelianVariety R.abelianVariety g) 5).comp
        (nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D).subtype))) :
    ∃ hA : A.variety.complexDimension = 4, HasPositiveMarkedKernel A hA m hK σK (labels τ)
      (nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e) := by
  classical
  let ε := Mumford.QuadraticCompanion.chosenType hK (σK (K := K))
  have hε : ε.val σK = true := by simp [ε,Mumford.QuadraticCompanion.chosenType]
  let S := auxiliaryFactor B.abelianVariety R.abelianVariety
  let U := nativeWordImage 4 S D
  let d := nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e
  obtain ⟨hA,_,_⟩ := fourfold_and_polarization_of_split_words A d
  have hE' : finrank ℚ E = 6 := by
    rw [← Module.finrank_mul_finrank ℚ K E,hK,hE]
  have hB : B.abelianVariety.variety.complexDimension = 6 := by
    have h := B.comparison.finrank_eq
    rw [Module.finrank_prod,hE',abelian_h1_finrank] at h
    omega
  have hR : R.abelianVariety.variety.complexDimension = 1 := by
    have h := R.comparison.finrank_eq
    rw [hK,abelian_h1_finrank] at h
    omega
  obtain ⟨f,hf,s,hs,hMark⟩ := exists_rational_nativeCorestriction_exteriorMap B R
    hK hE τ realLabels hLabels b hb z hz hn a ha hga A e
  let fU := f.comp U.subtype
  obtain ⟨H,hH,_,hfU⟩ := native_normalized_cube_weightOne_comparison m B R (canonicalH1 A.variety)
    d (Module.finBasisOfFinrankEq K E hE) τ (fun i => τ i (algebraMap F E b)) (algebraMap K ℂ z)
    f hf active M hW hm hε horient hplus hminus D hSpan
  obtain ⟨G,_,hG⟩ := exists_canonical_auxiliary_kernel_on_normalized_subspace
    Z hX A B.abelianVariety R.abelianVariety hA hB hR L pr g U H fU hfU
    (fun u hu => by rw [hH] at hu; exact hu) hSupport
  refine ⟨hA,hasPositiveMarkedKernel_of_normalized_subspace A hA m hK σK (labels τ) d B R U fU G hG s hs ?_⟩
  intro w
  have hw : projectedOrientedWord B R τ true w ∈ (U.subtype.baseChange ℂ).range := by
    rw [show (U.subtype.baseChange ℂ).range = _ from hSpan]
    exact Submodule.subset_span (Set.mem_range_self (true,w))
  obtain ⟨u,hu⟩ := hw
  let v := fun j => markedAuxiliarySlotFamily (markedHodge m) B (labels τ) ε R σK j
    (Fin.append w (fun _ : Fin 2 => 0) j)
  have hv : U.subtype.baseChange ℂ u =
      (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
        (nativeH1ProductClass ℂ 4 S v) := hu
  refine ⟨u,hv,?_⟩
  change (f.comp U.subtype).baseChange ℂ u = _
  rw [LinearMap.baseChange_comp,LinearMap.comp_apply]
  exact (congrArg (f.baseChange ℂ) hv).trans
    ((exteriorComparison_nativeCubeAverage B R d (Module.finBasisOfFinrankEq K E hE) τ
      (fun i => τ i (algebraMap F E b)) (algebraMap K ℂ z) f hf v).trans (hMark w))

#print axioms exists_positiveMarkedKernel_of_detecting_curves

end

end Mumford.MumfordSquare
