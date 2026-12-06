import MumfordUpstream.CompactSNCNativeCoordinates
import MumfordUpstream.AffineAbsoluteBoundaryChart
import MumfordUpstream.NormalCoordinateConnectedBasis

/-! The analytic complement of an actual compact scheme-theoretic
simple normal crossings boundary has a connected neighborhood basis. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set Filter ChartedSpace TopologicalSpace
open Mumford.Betti Mumford.CurveConstantExtension Mumford.ThomOpenBases
open MumfordUpstream.RelativeBoundaryCoordinates
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped Manifold Topology ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

attribute [local instance] OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.sectionAlgebra

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev R {W : Variety} (U : W.carrier.affineOpens) := Γ(W.toOver.left,U.1)
private abbrev E {W : Variety} (U : W.carrier.affineOpens) [IsDomain (R U)] :=
  Fin (genericDifferentialRank ℂ (R U)) → ℂ

variable {A : CS} {W : Variety} {j : A ⟶ W.toOver}
  [IsOpenImmersion j.left] (D : CompactSNCBoundary W j)

private abbrev X := TopCat.of W.analyticSpace
private def O : Opens (X (W := W)) :=
  ⟨range (schemeComplexPoints.map j),
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isOpen_range⟩

private theorem mem_open_iff_no_boundary (y : W.analyticSpace) :
    y ∈ O (j := j) ↔ ∀ i, y.underlying ∉ range (D.inclusion i).left := by
  change y ∈ range (schemeComplexPoints.map j) ↔ _
  rw [schemeComplexPoints.range_map_of_isOpenImmersion]
  change y.underlying ∈ range j.left ↔ _
  have h : range j.left = (⋃ i, range (D.inclusion i).left)ᶜ := by
    rw [← D.boundary, compl_compl]
  rw [h]
  simp only [mem_compl_iff, mem_iUnion, not_exists]

include D in
/-- Algebraic normal crossings ensure that rational constant sections
extend locally uniquely across the boundary, including singular fibres. -/
theorem CompactSNCBoundary.hasConnectedPreimageBasis :
    HasConnectedPreimageBasis (O (j := j)).inclusion' := by
  classical
  intro x V hxV
  let U₀ := O (j := j)
  let s := D.activeAt x.underlying
  by_cases hs : s.Nonempty
  · obtain ⟨U,hxU,_,hAvoid,hDeep⟩ := D.exists_affineAt
      (show x.underlying ∈ (⊤ : W.carrier.Opens) from trivial)
    let J := {i // i ∈ s}
    let I (i : J) := D.affineComponentIdeal U i.1
    let F : affineSchemeOver ℂ (R U) ⟶ W.toOver :=
      schemeComplexPoints.affineOpenSchemeMap W.toOver U.1 U.2
    let _ : IsOpenImmersion F.left := inferInstanceAs (IsOpenImmersion U.2.fromSpec)
    have hxR : x ∈ range (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2) := by
      rw [schemeComplexPoints.range_affineOpenPointMap]
      exact hxU
    obtain ⟨z₀,hz₀⟩ := hxR
    let z : affineComplexPoints (R U) := z₀
    have hz : schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 z = x := hz₀
    let _ : Nonempty (Spec (R U)) := ⟨z.toPrimeSpectrum⟩
    obtain ⟨hA,hS⟩ := affineVarietyOpen_ringProperties W (R := R U) F.left F.w
    let _ := hA
    let _ := hS
    have hMem (a : J) : (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 z).underlying ∈
        range (D.inclusion a.1).left := by
      rw [hz]
      exact (D.mem_activeAt x.underlying a.1).mp a.2
    have hxI : (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 z).underlying ∈
        range (divisorIntersectionIdeal D.component D.inclusion s).subschemeι := by
      rw [D.range_intersection]
      exact mem_iInter.mpr hMem
    choose hDom hSm hRank using fun a : J => D.affineComponent_ringProperties U a.1 z (hMem a)
    obtain ⟨k,hK⟩ := hDeep hs
    obtain ⟨hQ,hQS,y,hy,hRankY⟩ := D.affineIntersection_ringProperties U s hs k hK z hxI
    let _ := hQ
    let _ := hQS
    have hDimA := affineVarietyOpen_genericDifferentialRank W (R := R U) F z
    have hCodim (a : J) : letI := hDom a
        genericDifferentialRank ℂ (R U ⧸ I a) + 1 = genericDifferentialRank ℂ (R U) := by
      rw [hRank a,hDimA]
      exact D.codimOne a.1
    have hDim : genericDifferentialRank ℂ (R U ⧸ (⨆ a, I a)) + Fintype.card J =
        genericDifferentialRank ℂ (R U) := by
      rw [hRankY,hDimA,Fintype.card_coe]
      exact (D.intersections s hs).dimension k
    have hChart := exists_affineAbsoluteBoundaryChart I hDom hSm hCodim hDim y
    rw [hy] at hChart
    obtain ⟨a,_,hEq,e,he,he',_,_⟩ := hChart
    let c₀ := chartAt (E U) z
    let d := SmoothSchemeManifold.affineChartOnScheme (CommAlgCat.of ℂ (R U)) F c₀
    let c := d.trans e
    have hxd : x ∈ d.source := ⟨z,mem_chart_source _ _,hz⟩
    have hd : d x = c₀ z := by
      rw [← hz]
      exact SmoothSchemeManifold.affineChartOnScheme_apply (CommAlgCat.of ℂ (R U)) F c₀ z
    have hxE : d x ∈ e.source := by
      rw [hd]
      exact he
    have hxc : x ∈ c.source := ⟨hxd,hxE⟩
    have hNear (i : J) : ∀ᶠ q in 𝓝 x,
        q.underlying ∈ range (D.inclusion i.1).left ↔ (c q).1 i = 0 := by
      have ht : Tendsto (c₀.symm ∘ d) (𝓝 x) (𝓝 z) := by
        have h₁ : d x ∈ c₀.target := hd.symm ▸ c₀.map_source (mem_chart_source _ _)
        have h₂ : c₀.symm (d x) = z := by rw [hd,c₀.left_inv (mem_chart_source _ _)]
        have hT := (c₀.continuousAt_symm h₁).tendsto.comp (d.continuousAt hxd).tendsto
        rwa [h₂] at hT
      filter_upwards [d.open_source.mem_nhds hxd, ht.eventually (hEq i)] with q hq h
      have hPoint : schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 (c₀.symm (d q)) = q :=
        d.left_inv hq
      have hActual := (D.affinePoint_mem_component_iff U i.1 (c₀.symm (d q))).trans h
      rw [hPoint] at hActual
      change q.underlying ∈ range (D.inclusion i.1).left ↔ (e (d q)).1 i = 0
      exact hActual.trans (congrArg (fun t : J → ℂ => t i = 0) (he' (d q)).symm).to_iff
    obtain ⟨T,hSub,hOpen,hxT⟩ := mem_nhds_iff.mp (Filter.eventually_all.mpr hNear)
    let c' := c.restrOpen T hOpen
    have hxc' : x ∈ c'.source := by
      rw [OpenPartialHomeomorph.restrOpen_source]
      exact ⟨hxc,hxT⟩
    have hLocal (q : W.analyticSpace) (hq : q ∈ c'.source) :
        q ∈ U₀ ↔ ∀ i : J, (c' q).1 i ≠ 0 := by
      rw [OpenPartialHomeomorph.restrOpen_source] at hq
      have hAff : q.underlying ∈ U.1 := by
        obtain ⟨v,_,hv⟩ := hq.1.1
        have hy : q ∈ range (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2) :=
          ⟨v,hv⟩
        rwa [schemeComplexPoints.range_affineOpenPointMap] at hy
      rw [mem_open_iff_no_boundary D]
      constructor
      · intro h i
        exact mt (hSub hq.2 i).mpr (h i.1)
      · intro h i
        by_cases hi : i ∈ s
        · exact mt (hSub hq.2 ⟨i,hi⟩).mp (h ⟨i,hi⟩)
        · exact fun hqI => Set.disjoint_left.mp (hAvoid i hi) hAff hqI
    obtain ⟨P,hxP,hPV,hP,hPU⟩ := connectedNeighborhoods_of_normalCoordinateChart
      U₀ V x hxV c' hxc' hLocal
    let _ := hP
    let _ := hPU
    exact ⟨P,hxP,hPV,inferInstance,inferInstance,inferInstance⟩
  · have hxO : x ∈ U₀ := (mem_open_iff_no_boundary D x).mpr (fun i h =>
      hs ⟨i,(D.mem_activeAt x.underlying i).mpr h⟩)
    obtain ⟨P,hxP,hP,hPV⟩ :=
      charted_contractibleOpenBasis (E := W.analyticModel) x (V ⊓ U₀) ⟨hxV,hxO⟩
    let _ : ContractibleSpace P := hP
    have hInter : (P : Set (X (W := W))) ∩ (U₀ : Set (X (W := W))) = P :=
      Set.inter_eq_left.mpr (hPV.trans inf_le_right)
    have hPath : IsPathConnected (P : Set (X (W := W))) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    let _ : PathConnectedSpace ((Opens.map U₀.inclusion').obj P) :=
      pathConnected_preimage_open U₀ P (hInter.symm ▸ hPath)
    exact ⟨P,hxP,hPV.trans inf_le_left,inferInstance,inferInstance,inferInstance⟩

#print axioms CompactSNCBoundary.hasConnectedPreimageBasis

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
