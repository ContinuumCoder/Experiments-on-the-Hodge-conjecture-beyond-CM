import MumfordUpstream.NormalCrossingUnlabelledInvariance
import MumfordUpstream.NormalCrossingHorizontalLift
import MumfordUpstream.NormalCrossingHorizontalPartition
import MumfordUpstream.SmoothMarkedFlowOnOpen
import MumfordUpstream.StratifiedProductsFromMarkedFlow
import MumfordUpstream.StratifiedProductOpenBase

/-! A proper smooth family with a locally normal-crossing boundary has marked product charts. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open CategoryTheory Set Filter TopologicalSpace Topology Metric Mumford.Cubic
open MumfordUpstream.StratifiedProductFiber
open scoped Manifold Topology ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [T2Space M]
  [SigmaCompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

def HasRelativeNormalCrossingCharts (f : TopCat.of M ⟶ TopCat.of ℂ) (Y : Set M) (N : Opens ℂ) : Prop :=
  ∀ x : M, f x ∈ N →
    ∃ (n : ℕ) (K : Type) (_ : NormedAddCommGroup K) (_ : NormedSpace ℝ K)
      (c : OpenPartialHomeomorph M (ℂ × ((Fin n → ℂ) × K))),
      x ∈ c.source ∧ ContMDiffAt I 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) ∞ c x ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) I ∞ c.symm (c x) ∧
      (∀ᶠ y in 𝓝 x, f y = (c y).1) ∧
      (∀ᶠ y in 𝓝 x, y ∈ Y ↔ ∃ i, (c y).2.1 i = 0)

/-- The marked support need only have local branch coordinates, and the
projection need only be proper after restriction to the base window. -/
theorem exists_stratifiedProduct_of_localNormalCrossings_overOpen
    (f : TopCat.of M ⟶ TopCat.of ℂ) (Y : Set M) (hY : IsClosed Y)
    (N : Opens ℂ) (s : ℂ) (hs : s ∈ N)
    (hp : ∀ O : Opens ℂ, O ≤ N → IsProperMap (openBaseProjection f O))
    (hChart : HasRelativeNormalCrossingCharts (I := I) f Y N) :
    ∃ T : Opens ℂ, s ∈ T ∧ T ≤ N ∧ ContractibleSpace T ∧
      Nonempty (StratifiedProductChart f Yᶜ s T) := by
  classical
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (N.isOpen.mem_nhds hs)
  let r := ε / 2
  have hr : 0 < r := by positivity
  have hrε : r < ε := by dsimp [r]; linarith
  have hDisk : closedBall s r ⊆ N := fun _ ht => hBall (closedBall_subset_ball hrε ht)
  let O : Opens ℂ := ⟨ball s r,isOpen_ball⟩
  have hsO : s ∈ O := mem_ball_self hr
  have hON : O ≤ N := fun _ h => hDisk (ball_subset_closedBall h)
  have hProper : IsProperMap (openBaseProjection f O) := hp O hON
  let U := f ⁻¹' (O : Set ℂ)
  let K₀ := f ⁻¹' closedBall s r
  have hU : IsOpen U := O.isOpen.preimage f.hom.continuous
  have hK : IsClosed K₀ := isClosed_closedBall.preimage f.hom.continuous
  have hUK : U ⊆ K₀ := fun _ h => ball_subset_closedBall h
  let D : Unit → Set M := fun _ => Y
  have hBdiff (x : M) (hx : x ∈ K₀) : MDifferentiableAt I 𝓘(ℝ,ℂ) f x := by
    obtain ⟨n,A,hA,hA',c,_,hC,_,hPar,_⟩ := hChart x (hDisk hx)
    let _ := hA
    let _ := hA'
    have hD := (ContinuousLinearMap.fst ℝ ℂ ((Fin n → ℂ) × A)).contMDiff.contMDiffAt.comp x hC
    exact (hD.mdifferentiableAt (by simp)).congr_of_eventuallyEq hPar
  have hLocal (x : M) (hx : x ∈ K₀) (θ : ℂ) :
      ∃ (U₀ : Set M) (_ : IsOpen U₀) (_ : x ∈ U₀) (v : (y : M) → TangentSpace I y),
        (∀ y ∈ U₀, ContMDiffAt I I.tangent 1 (fun z => (⟨z,v z⟩ : TangentBundle I M)) y) ∧
        ∀ y ∈ U₀, mfderiv I 𝓘(ℝ,ℂ) f y (v y) = θ ∧
          ∀ j, y ∈ D j → v y ∈ tangentOfVanishingIdeal (I := I) (D j) y := by
    obtain ⟨n,A,hA,hA',c,hc,hC,hCi,hPar,hD⟩ := hChart x (hDisk hx)
    let _ := hA
    let _ := hA'
    let b (_ : Unit) (z : (Fin n → ℂ) × A) : ℂ := ∏ i, z.1 i
    have hb : ∀ᶠ y in 𝓝 x, ∀ j, y ∈ D j ↔ b j (c y).2 = 0 := by
      filter_upwards [hD] with y hy j
      rw [hy]
      exact (Finset.prod_eq_zero_iff.trans (by simp)).symm
    exact normalChart_exists_localHorizontalTangent c f D b θ hc
      (hC.of_le (by simp)) (hCi.of_le (by simp)) hPar hb
  have hMotion (θ : ℂ) : ∃ v : (x : M) → TangentSpace I x,
      (∀ x, ContMDiffAt I I.tangent 1 (fun y => (⟨y,v y⟩ : TangentBundle I M)) x) ∧
      ∃ A : MarkedLocalMotion (f ∘ Subtype.val) (boundaryMark D ∘ Subtype.val)
          (Subtype.val : U → M) v θ,
        (openBaseProjection f O ⁻¹' {⟨s,hsO⟩} : Set U) ⊆ A.source ∧ A.FollowsEverywhere := by
    obtain ⟨v,hv,hTan⟩ := exists_smoothHorizontalTangentField f D θ hK (fun x hx => hLocal x hx θ)
    refine ⟨v,hv,?_⟩
    have hLoc (j : Unit) (γ : ℝ → M) (t : ℝ) (ht : γ t ∈ U) (htY : γ t ∈ D j)
        (hγ : IsMIntegralCurveAt γ v t) : ∀ᶠ z in 𝓝 t, γ z ∈ D j := by
      obtain ⟨n,A,hA,hA',c,hc,hC,hCi,_,hD⟩ := hChart (γ t) (hDisk (hUK ht))
      let _ := hA
      let _ := hA'
      refine eventually_mem_unlabelledBoundary_of_integralCurve c Y v γ t hc htY
        (hC.of_le (by simp)) (hCi.of_le (by simp)) (Filter.Eventually.of_forall hv) hD ?_ hγ
      have hNear : ∀ᶠ y in 𝓝 (γ t), y ∈ U := hU.mem_nhds ht
      exact hNear.mono (fun y hy => (hTan y (hUK hy)).2 j)
    choose A hA hFlow using fun x : U => exists_markedHorizontalFlow_onOpen D (fun _ => hY)
      f v θ hU (fun y _ => hv y) (fun y hy => ⟨hBdiff y (hUK hy),(hTan y (hUK hy)).1⟩) hLoc x
    let C : Set U := openBaseProjection f O ⁻¹' {⟨s,hsO⟩}
    exact exists_gluedSmoothMarkedLocalMotion Subtype.val_injective (fun x => hv x.val)
      C (hProper.isCompact_preimage isCompact_singleton) A (fun x _ => hA x) hFlow
  obtain ⟨v,hv,H₀,hH,hFlowH⟩ := hMotion 1
  obtain ⟨w,hw,K₁,hK',hFlowK⟩ := hMotion Complex.I
  obtain ⟨T,hsT,_,hCon,⟨C⟩⟩ :=
    exists_stratifiedProduct_of_reversibleLocalMotions (I := I) (openBaseProjection f O) hProper
      ⟨s,hsO⟩ ⊤ (by trivial) Subtype.val O.isOpenEmbedding' (boundaryMark D ∘ Subtype.val)
      Subtype.val v w H₀ K₁
      (MarkedLocalMotion.retrace_of_smooth Subtype.val_injective (fun x => hv x.val) H₀ hFlowH)
      (MarkedLocalMotion.retrace_of_smooth Subtype.val_injective (fun x => hw x.val) K₁ hFlowK)
      hH hK'
  let _ := hCon
  have hReg : {x : U | (boundaryMark D ∘ Subtype.val) x = none} = Subtype.val ⁻¹' Yᶜ := by
    ext x
    exact (boundaryMark_eq_none D x.val).trans ⟨fun h => h (),fun h _ => h⟩
  rw [hReg] at C
  let T₀ : Opens ℂ := openBaseImage (S := TopCat.of ℂ) O T
  refine ⟨T₀,⟨⟨s,hsO⟩,hsT,rfl⟩,?_,contractibleSpace_openBaseImage (S := TopCat.of ℂ) O T,⟨C.extendOpenBase f O⟩⟩
  rintro _ ⟨y,_,rfl⟩
  exact hDisk (ball_subset_closedBall y.property)

theorem exists_stratifiedProduct_of_localNormalCrossings
    (f : TopCat.of M ⟶ TopCat.of ℂ) (hp : IsProperMap f)
    (Y : Set M) (hY : IsClosed Y) (N : Opens ℂ) (s : ℂ) (hs : s ∈ N)
    (hChart : HasRelativeNormalCrossingCharts (I := I) f Y N) :
    ∃ T : Opens ℂ, s ∈ T ∧ T ≤ N ∧ ContractibleSpace T ∧
      Nonempty (StratifiedProductChart f Yᶜ s T) :=
  exists_stratifiedProduct_of_localNormalCrossings_overOpen f Y hY N s hs
    (fun O _ => hp.restrictPreimage (O : Set ℂ)) hChart

#print axioms exists_stratifiedProduct_of_localNormalCrossings
#print axioms exists_stratifiedProduct_of_localNormalCrossings_overOpen

end
end MumfordUpstream.RelativeBoundaryCoordinates
