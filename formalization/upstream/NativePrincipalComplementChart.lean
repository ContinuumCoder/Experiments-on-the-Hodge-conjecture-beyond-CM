import MumfordUpstream.NativeHolomorphicExteriorPullback
import MumfordUpstream.HolomorphicNormalChartPoincare
import OAI.AlgebraicGeometry.CycleClass.Thom.Open.HolomorphicEmbeddingRestriction

/-! A normalized chart on the ambient variety identifies the genuine
open complement there with the punctured normal coordinate chart. -/

namespace MumfordUpstream.LogarithmicMeridian

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000

variable {U Y : Over complexBase} [IsIntegral U.left] [Smooth U.hom] [IsIntegral Y.left] [Smooth Y.hom]
  (j : U ⟶ Y) [IsOpenImmersion j.left]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
  (Q : OpenPartialHomeomorph (schemeComplexPoints Y) (N × ℂ))

private abbrev f := schemeComplexPoints.map j
private abbrev M₁ := RegularSmoothness.NativeModel U
private abbrev M₂ := RegularSmoothness.NativeModel Y

abbrev principalComplementChartSource := preimageOpen j (⟨Q.source,Q.open_source⟩ : Opens (schemeComplexPoints Y))
abbrev principalComplementChartTarget := normalChartPuncturedOpen (⟨Q.target,Q.open_target⟩ : Opens (N × ℂ))

variable (hComplement : ∀ z ∈ Q.source, (Q z).2 ≠ 0 ↔ z ∈ Set.range (f j))

/-- The actual complement point under the ambient normalized chart. -/
def principalComplementChartMap (x : principalComplementChartSource j Q) : principalComplementChartTarget Q :=
  ⟨Q (f j x.val),Q.map_source x.property,(hComplement (f j x.val) x.property).mpr ⟨x.val,rfl⟩⟩

theorem principalComplementChartMap_bijective : Function.Bijective (principalComplementChartMap j Q hComplement) := by
  constructor
  · intro x y h
    have hI := (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isEmbedding.injective
    exact Subtype.ext (hI (Q.injOn x.property y.property (congrArg Subtype.val h)))
  · intro z
    let y := Q.symm z.val
    have hy : y ∈ Q.source := Q.map_target z.property.1
    have hqy : Q y = z.val := Q.right_inv z.property.1
    have h2 : (Q y).2 ≠ 0 := fun h => z.property.2 ((congrArg Prod.snd hqy).symm.trans h)
    obtain ⟨x,hx⟩ := (hComplement y hy).mp h2
    have hx' : f j x ∈ Q.source := hx.symm ▸ hy
    exact ⟨⟨x,hx'⟩,Subtype.ext ((congrArg Q hx).trans hqy)⟩

variable (hQ : ContMDiffOn 𝓘(ℂ,M₂ (Y := Y)) 𝓘(ℂ,N × ℂ) ω Q Q.source)
  (hQ' : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,M₂ (Y := Y)) ω Q.symm Q.target)

include hQ in
theorem principalComplementChartMap_analytic :
    ContMDiff 𝓘(ℂ,M₁ (U := U)) 𝓘(ℂ,N × ℂ) ω (principalComplementChartMap j Q hComplement) := by
  let S := principalComplementChartSource j Q
  let T := principalComplementChartTarget Q
  let F := principalComplementChartMap j Q hComplement
  apply (RegularLocusComplement.contMDiff_intoOpen_iff (𝕜 := ℂ) («E» := M₁ (U := U)) (F := N × ℂ) T F ω).mp
  let hF := (IntrinsicSmoothSchemeMaps.contMDiff_nativeScheme_map j ω).comp
    (show ContMDiff 𝓘(ℂ,M₁ (U := U)) 𝓘(ℂ,M₁ (U := U)) ω (Subtype.val : S → schemeComplexPoints U) from contMDiff_subtype_val)
  change ContMDiff 𝓘(ℂ,M₁ (U := U)) 𝓘(ℂ,N × ℂ) ω
    (Q ∘ (f j ∘ (Subtype.val : S → schemeComplexPoints U)))
  intro x
  exact (hQ.contMDiffAt (Q.open_source.mem_nhds x.property)).comp x (hF.contMDiffAt)

include hQ hQ' in
theorem principalComplementChartMap_mfderiv_bijective (x : principalComplementChartSource j Q) :
    Function.Bijective (mfderiv 𝓘(ℂ,M₁ (U := U)) 𝓘(ℂ,N × ℂ) (principalComplementChartMap j Q hComplement) x) := by
  let S := principalComplementChartSource j Q
  let T := principalComplementChartTarget Q
  let F := principalComplementChartMap j Q hComplement
  let I := 𝓘(ℂ,M₁ (U := U))
  let J := 𝓘(ℂ,M₂ (Y := Y))
  let K := 𝓘(ℂ,N × ℂ)
  let p : schemeComplexPoints U → N × ℂ := Q ∘ f j
  have h₁ : MDifferentiableAt I J (f j) x.val :=
    (IntrinsicSmoothSchemeMaps.contMDiff_nativeScheme_map j ω).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt J K Q (f j x.val) :=
    (hQ.contMDiffAt (Q.open_source.mem_nhds x.property)).mdifferentiableAt (by simp)
  have h₃ : MDifferentiableAt I I (Subtype.val : S → schemeComplexPoints U) x :=
    contMDiff_subtype_val.mdifferentiableAt (by simp : (ω : ℕ∞ω) ≠ 0)
  have hq : Q.MDifferentiable J K := ⟨hQ.mdifferentiableOn (by simp),hQ'.mdifferentiableOn (by simp)⟩
  have hb : Function.Bijective (mfderiv I K p x.val) := by
    rw [show mfderiv I K p x.val = (mfderiv J K Q (f j x.val)).comp (mfderiv I J (f j) x.val)
      from mfderiv_comp x.val h₂ h₁]
    exact (hq.mfderiv_bijective x.property).comp (IntrinsicOpenDifferential.mfderiv_nativeScheme_openImmersion_bijective j x.val)
  have he := RegularLocusComplement.mfderiv_intoOpen_eq (𝕜 := ℂ) («E» := M₁ (U := U)) (F := N × ℂ) T F x
  change mfderiv I K F x = mfderiv I K (p ∘ Subtype.val) x at he
  rw [mfderiv_comp x (h₂.comp x.val h₁) h₃,
    OAI.AlgebraicGeometry.CycleClass.Thom.Open.InclusionDifferential.Constructions.Manifold.mfderiv_subtypeVal] at he
  let L : M₁ (U := U) →L[ℂ] (N × ℂ) := mfderiv I K p x.val
  change (mfderiv I K F x : M₁ (U := U) →L[ℂ] (N × ℂ)) = L.comp (ContinuousLinearMap.id ℂ (M₁ (U := U))) at he
  exact (congrArg (fun l : M₁ (U := U) →L[ℂ] (N × ℂ) => Function.Bijective l) (he.trans L.comp_id)).mpr hb

/-- The actual complement admits the literal punctured normal chart. -/
def principalComplementChartDiffeomorph : Diffeomorph 𝓘(ℂ,M₁ (U := U)) 𝓘(ℂ,N × ℂ)
    (principalComplementChartSource j Q) (principalComplementChartTarget Q) ω := by
  apply IsLocalDiffeomorph.diffeomorphOfBijective (f := principalComplementChartMap j Q hComplement)
  · intro x
    exact OAI.AlgebraicGeometry.CycleClass.Thom.AnalyticLocalInverseAt.Constructions.isLocalDiffeomorphAt_of_bijective_mfderiv
      _ x (principalComplementChartMap_analytic j Q hComplement hQ x)
      (principalComplementChartMap_mfderiv_bijective j Q hComplement hQ hQ' x)
  · exact principalComplementChartMap_bijective j Q hComplement

#print axioms principalComplementChartDiffeomorph

end
end MumfordUpstream.LogarithmicMeridian
