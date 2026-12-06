import MumfordUpstream.NativeNormalizedCubeHodge
import MumfordUpstream.CurveTransposeHodgeOnSubspace
import MumfordUpstream.MumfordAuxiliaryKernelOnSubspace
import MumfordUpstream.Mumford1969ProjectedKernel

/-! # The two-cycle construction from support on the normalized cube -/

namespace Mumford.MumfordSquare

open CategoryTheory Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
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

variable {I : Type} [Fintype I] [DecidableEq I] {C : I → Variety} {X : Variety}

/-- For the literal geometric normalized source, injectivity of the
transposed support cycles after pullback is enough to construct the positive
marked algebraic kernel. The determinant comparison and the geometric Hodge
typing are supplied by the proof. -/
theorem hasPositiveMarkedKernel_of_supported_normalized_cube
    [∀ i, PathConnectedSpace (C i).analyticSpace] [PathConnectedSpace X.analyticSpace]
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (J : WeightOneHodgeStructure (CurveCohomology C))
    (Jᵢ : ∀ i, WeightOneHodgeStructure ((C i).rationalCohomology 1))
    (hcanonical : ∀ i, IsCanonicalH1 (C i) (Jᵢ i))
    (hTypes : ∀ x : Complexification (CurveCohomology C),
      x ∈ J.holomorphic ↔ ∀ i, (LinearMap.proj i).baseChange ℂ x ∈ (Jᵢ i).holomorphic)
    (PU : CM.Polarization.WeightOnePolarization J) (hPU : PU.form = curvePairing Z)
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (realLabels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, realLabels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (A : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ]
      fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z))
    (m : MarkedPeriod E) (active : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hW : weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis
        (nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e))
        (oneFactorMatrix active M))
    (hm : m.active = labels τ active) (horient : ∀ i, m.orient (labels τ i) = true)
    (hplus : ∀ x ∈ m.holomorphicAt m.active, M.mulVec ![x.1, x.2] = Complex.I • ![x.1, x.2])
    (hminus : ∀ x ∈ m.antiholomorphicAt m.active, M.mulVec ![x.1, x.2] = -Complex.I • ![x.1, x.2])
    (B : CMKnownResults.CM.HodgeRealization (markedHodge m))
    (R : CMKnownResults.CM.HodgeRealization (ellipticHodge hK))
    (hB : B.abelianVariety.variety.complexDimension = 6)
    (hR : R.abelianVariety.variety.complexDimension = 1)
    (L : Fin 5 → Variety) (pr : ∀ i, X.toOver ⟶ (L i).toOver)
    (g : ∀ i, (L i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (D : Module.End ℚ ((auxiliaryProduct B.abelianVariety R.abelianVariety).variety.rationalCohomology 5))
    (hSpan : ((nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D).subtype.baseChange ℂ).range =
      Submodule.span ℂ (Set.range fun ow : Bool × Word => projectedOrientedWord B R τ ow.1 ow.2))
    (hSupport : Function.Injective ((sumTranspose Z).comp
      ((pullback (auxiliaryComparison L pr B.abelianVariety R.abelianVariety g) 5).comp
        (nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D).subtype))) :
    HasPositiveMarkedKernel A hA m hK σK (labels τ)
      (nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e) := by
  classical
  let ε := Mumford.QuadraticCompanion.chosenType hK (σK (K := K))
  have hε : ε.val σK = true := by simp [ε, Mumford.QuadraticCompanion.chosenType]
  let S := auxiliaryFactor B.abelianVariety R.abelianVariety
  let U := nativeWordImage 4 S D
  let P := (auxiliaryProduct B.abelianVariety R.abelianVariety).variety
  let d := nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e
  obtain ⟨f,hf,s,hs,hMark⟩ := exists_rational_nativeCorestriction_exteriorMap B R
    hK hE τ realLabels hLabels b hb z hz hn a ha hga A e
  let fU := f.comp U.subtype
  obtain ⟨H,hH,_,hfU⟩ := native_normalized_cube_weightOne_comparison m B R (canonicalH1 A.variety)
    d (Module.finBasisOfFinrankEq K E hE) τ (fun i => τ i (algebraMap F E b)) (algebraMap K ℂ z)
    f hf active M hW hm hε horient hplus hminus D hSpan
  let q := auxiliaryComparison L pr B.abelianVariety R.abelianVariety g
  let r := (pullback q 5).comp U.subtype
  have hTranspose : IsHodgeMap H J ((sumTranspose Z).comp r) :=
    sumTranspose_isHodgeMap_of_geometric_type Z H J Jᵢ hcanonical hTypes PU hPU r (fun u hu => by
      apply pullback_subspace_mem_fifth_hodge_type q U u
      rw [hH] at hu
      exact hu)
  obtain ⟨G,_,hG⟩ := exists_auxiliaryKernel_of_transpose_on_normalized_subspace
    Z hX J Jᵢ hcanonical hTypes PU hPU A B.abelianVariety R.abelianVariety hA hB hR
    L pr g U H fU hfU hTranspose hSupport
  apply hasPositiveMarkedKernel_of_normalized_subspace A hA m hK σK (labels τ) d B R U fU G hG s hs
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
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
  refine (congrArg (f.baseChange ℂ) hv).trans ?_
  exact (exteriorComparison_nativeCubeAverage B R d (Module.finBasisOfFinrankEq K E hE) τ
    (fun i => τ i (algebraMap F E b)) (algebraMap K ℂ z) f hf v).trans (hMark w)

#print axioms hasPositiveMarkedKernel_of_supported_normalized_cube

end

end Mumford.MumfordSquare
