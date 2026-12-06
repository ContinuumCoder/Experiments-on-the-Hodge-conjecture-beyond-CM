import MumfordUpstream.CompactSNCBoundaryInvariance
import MumfordUpstream.SmoothMarkedFlowOnOpen
import MumfordUpstream.StratifiedProductsFromMarkedFlow
import MumfordUpstream.StratifiedProductOpenBase

/-! The relative SNC coordinates yield a product of the actual
projective family and its marked open around every smooth parameter. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set Filter TopologicalSpace Topology Metric
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.RelativeBoundaryCoordinates
open MumfordUpstream.StratifiedProductFiber
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Manifold Topology ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev P := MvPolynomial Unit ℂ
private abbrev analyticMap {X Y : CS} (f : X ⟶ Y) := schemeComplexPointsFunctor.map f

variable {A B : CS} {W : Variety} {j : A ⟶ W.toOver} (D : CompactSNCBoundary W j)

theorem CompactSNCBoundary.exists_stratifiedProduct_in_chart
    [T2Space (schemeComplexPoints B)]
    (f : W.toOver ⟶ B) (b : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion b.left]
    (hp : IsProperMap (analyticMap f))
    (V : B.left.Opens) (N : Opens (schemeComplexPoints B)) (s : schemeComplexPoints B)
    (hs : s ∈ N) (hsV : s.underlying ∈ V) (hsb : s.underlying ∈ range b.left)
    (hSmooth : Smooth (f.left ∣_ V))
    (hS : ∀ (q : Finset (Fin D.count)) (hq : q.Nonempty)
      (k : Fin (D.intersections q hq).count),
      let L := D.intersections q hq
      let π : (L.piece k).toOver ⟶ W.toOver := Over.homMk
        (L.inclusion k ≫ (divisorIntersectionIdeal D.component D.inclusion q).subschemeι) (L.overBase k)
      Smooth ((π ≫ f).left ∣_ V) ∨ Disjoint (range (π ≫ f).left) (V : Set B.left)) :
    ∃ T : Opens (schemeComplexPoints B), s ∈ T ∧ T ≤ N ∧ ContractibleSpace T ∧
      Nonempty (StratifiedProductChart (analyticMap f) {x | ∀ i, x ∉ D.analyticComponent i} s T) := by
  classical
  let M := W.analyticSpace
  let I := 𝓘(ℝ,W.analyticModel)
  let p : TopCat.of M ⟶ TopCat.of (schemeComplexPoints B) := analyticMap f
  have hp₀ : IsProperMap p := hp
  let Q := (N : Set (schemeComplexPoints B)) ∩ {x | x.underlying ∈ V}
  let e := parameterChartOnComplexPoints b
  let B₀ (x : M) := e.symm (schemeComplexPoints.map f x)
  have he := parameterChartOnComplexPoints_isOpenEmbedding b
  have hQ : IsOpen Q := N.isOpen.inter (V.isOpen.preimage schemeComplexPoints.continuous_underlying)
  obtain ⟨c,hc⟩ := (mem_parameterChartOnComplexPoints_range_iff b s).mpr hsb
  have hsQ : e c ∈ Q := hc.symm ▸ show s ∈ Q from ⟨hs,hsV⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (he.continuous.continuousAt.preimage_mem_nhds
    (hQ.mem_nhds hsQ))
  let r := ε / 2
  have hr : 0 < r := by positivity
  have hrε : r < ε := by dsimp [r]; linarith
  have hDisk : closedBall c r ⊆ e ⁻¹' Q := fun t ht => hBall (closedBall_subset_ball hrε ht)
  let O : Opens (schemeComplexPoints B) := ⟨e '' ball c r,he.isOpenMap _ isOpen_ball⟩
  have hsO : s ∈ O := ⟨c,mem_ball_self hr,hc⟩
  have hOQ : (O : Set (schemeComplexPoints B)) ⊆ Q := by
    rintro _ ⟨t,ht,rfl⟩
    exact hDisk (ball_subset_closedBall ht)
  let U := p ⁻¹' (O : Set (schemeComplexPoints B))
  let K := p ⁻¹' (e '' closedBall c r)
  have hU : IsOpen U := O.isOpen.preimage p.hom.continuous
  have hK : IsClosed K := ((isCompact_closedBall _ _).image he.continuous).isClosed.preimage p.hom.continuous
  have hUK : U ⊆ K := by
    rintro x ⟨t,ht,h⟩
    exact ⟨t,ball_subset_closedBall ht,h⟩
  have hV (x : M) (hx : x ∈ K) : f.left x.underlying ∈ V := by
    obtain ⟨t,ht,heq⟩ := hx
    have h : (e t).underlying ∈ V := (hDisk ht).2
    have heq' : e t = schemeComplexPoints.map f x := heq
    rwa [heq',schemeComplexPoints.underlying_map] at h
  have hb (x : M) (hx : x ∈ K) : f.left x.underlying ∈ range b.left := by
    obtain ⟨t,_,ht⟩ := hx
    have h := (mem_parameterChartOnComplexPoints_range_iff b (schemeComplexPoints.map f x)).mp ⟨t,ht⟩
    rwa [schemeComplexPoints.underlying_map] at h
  have hBdiff (x : M) (hx : x ∈ K) : MDifferentiableAt I 𝓘(ℝ,ℂ) B₀ x := by
    obtain ⟨K',hK',hK'',d,_,hD,_,hPar,_⟩ := D.exists_nativeJointChart
      f b V x (hV x hx) (hb x hx) hSmooth (fun hq k => hS _ hq k)
    let _ := hK'
    let _ := hK''
    have hReg := (ContinuousLinearMap.fst ℝ ℂ _).contMDiff.contMDiffAt.comp x hD
    exact (hReg.mdifferentiableAt (by simp)).congr_of_eventuallyEq hPar
  have hMotion (θ : ℂ) : ∃ v : (x : M) → TangentSpace I x,
      (∀ x, ContMDiffAt I I.tangent 1 (fun y => (⟨y,v y⟩ : TangentBundle I M)) x) ∧
      ∃ A : MarkedLocalMotion (B₀ ∘ Subtype.val) (boundaryMark D.analyticComponent ∘ Subtype.val)
          (Subtype.val : U → M) v θ,
        (openBaseProjection p O ⁻¹' {⟨s,hsO⟩} : Set U) ⊆ A.source ∧ A.FollowsEverywhere := by
    obtain ⟨v,hv,hTan⟩ := exists_smoothHorizontalTangentField B₀ D.analyticComponent θ hK
      (fun x hx => D.exists_localHorizontalTangent f b V x (hV x hx) (hb x hx)
        hSmooth (fun hq k => hS _ hq k) θ)
    refine ⟨v,hv,?_⟩
    have hLoc (i : Fin D.count) (γ : ℝ → M) (t : ℝ) (ht : γ t ∈ U) (htD : γ t ∈ D.analyticComponent i)
        (hγ : IsMIntegralCurveAt γ v t) : ∀ᶠ u in 𝓝 t, γ u ∈ D.analyticComponent i := by
      apply D.eventually_mem_component_of_integralCurve f b V i γ t (hV _ (hUK ht))
        (hb _ (hUK ht)) hSmooth (fun hq k => hS _ hq k) v (hv _) htD _ hγ
      have hNear : ∀ᶠ y in 𝓝 (γ t), y ∈ U := hU.mem_nhds ht
      exact hNear.mono (fun y hy => (hTan y (hUK hy)).2 i)
    have hEach (x : U) := exists_markedHorizontalFlow_onOpen D.analyticComponent D.isClosed_analyticComponent
      B₀ v θ hU (fun y _ => hv y) (fun y hy => ⟨hBdiff y (hUK hy),(hTan y (hUK hy)).1⟩) hLoc x
    choose A hA hFlow using hEach
    let C : Set U := openBaseProjection p O ⁻¹' {⟨s,hsO⟩}
    have hProper : IsProperMap (openBaseProjection p O) := hp₀.restrictPreimage (O : Set (schemeComplexPoints B))
    exact exists_gluedSmoothMarkedLocalMotion Subtype.val_injective (fun x => hv x.val)
      C (hProper.isCompact_preimage isCompact_singleton) A (fun x _ => hA x) hFlow
  obtain ⟨v,hv,H,hH,hFlowH⟩ := hMotion 1
  obtain ⟨w,hw,K',hK',hFlowK⟩ := hMotion Complex.I
  let e₀ : O → ℂ := fun x => e.symm x.val
  have he₀ : IsOpenEmbedding e₀ := by
    let E₀ : ball c r → schemeComplexPoints B := fun z => e z.val
    have hE₀ : IsOpenEmbedding E₀ := he.comp isOpen_ball.isOpenEmbedding_subtypeVal
    have hRange : range E₀ = (O : Set (schemeComplexPoints B)) := by
      ext x
      exact ⟨fun ⟨z,hz⟩ => ⟨z.val,z.property,hz⟩,fun ⟨z,hz,h⟩ => ⟨⟨z,hz⟩,h⟩⟩
    let u : ball c r ≃ₜ O := hE₀.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)
    have hEq : e₀ = Subtype.val ∘ u.symm := by
      funext x
      have hh : e (u.symm x).val = x.val := congrArg Subtype.val (u.apply_symm_apply x)
      change e.symm x.val = (u.symm x).val
      rw [← hh]
      exact e.left_inv (by trivial)
    rw [hEq]
    exact isOpen_ball.isOpenEmbedding_subtypeVal.comp u.symm.isOpenEmbedding
  have hProper : IsProperMap (openBaseProjection p O) := hp₀.restrictPreimage (O : Set (schemeComplexPoints B))
  obtain ⟨T,hsT,_,hCon,⟨C⟩⟩ :=
    exists_stratifiedProduct_of_reversibleLocalMotions (I := I) (openBaseProjection p O) hProper
      ⟨s,hsO⟩ ⊤ (by trivial) e₀ he₀ (boundaryMark D.analyticComponent ∘ Subtype.val)
      Subtype.val v w H K'
      (MarkedLocalMotion.retrace_of_smooth Subtype.val_injective (fun x => hv x.val) H hFlowH)
      (MarkedLocalMotion.retrace_of_smooth Subtype.val_injective (fun x => hw x.val) K' hFlowK)
      hH hK'
  let _ := hCon
  have hReg : {x : U | (boundaryMark D.analyticComponent ∘ Subtype.val) x = none} =
      Subtype.val ⁻¹' {x : M | ∀ i, x ∉ D.analyticComponent i} := by
    ext x
    exact boundaryMark_eq_none D.analyticComponent x.val
  rw [hReg] at C
  let T₀ : Opens (schemeComplexPoints B) := openBaseImage (S := TopCat.of (schemeComplexPoints B)) O T
  refine ⟨T₀,?_,?_,?_,?_⟩
  · exact ⟨⟨s,hsO⟩,hsT,rfl⟩
  · rintro _ ⟨y,_,rfl⟩
    exact (hOQ y.property).1
  · exact contractibleSpace_openBaseImage (S := TopCat.of (schemeComplexPoints B)) O T
  · exact ⟨C.extendOpenBase p O⟩

#print axioms CompactSNCBoundary.exists_stratifiedProduct_in_chart

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
