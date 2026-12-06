import MumfordUpstream.CompactSNCFlowProduct
import MumfordUpstream.ContractibleProductChartOpenBaseChange
import MumfordUpstream.CyclicPeriodCompactParameterPoints

/-! The ordinary and marked proper local product statements of the
relative SNC isotopy theorem follow from the horizontal flow. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set TopologicalSpace Topology
open Mumford.Betti Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open MumfordUpstream.RelativeBoundaryCoordinates
open MumfordUpstream.StratifiedProductFiber
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.RationalDirectImageOpenBaseChange
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

theorem projectiveSNCIsotopy_proved : ProjectiveSNCIsotopy := by
  intro A W f i hi D U V hV hS _ _ hStrata
  let S := schemeComplexPointsFunctor.obj compactPeriodParameterLine
  let p := schemeComplexPointsFunctor.map f
  let pV := restrictedMap p V
  let : IsOpenImmersion i.left := hi
  let : T2Space S := compactPeriodParameterLine_t2Space
  let : T2Space (schemeComplexPoints compactPeriodParameterLine) := compactPeriodParameterLine_t2Space
  let : CompactSpace W.analyticSpace := inferInstance
  let : CompactSpace (schemeComplexPointsFunctor.obj W.toOver) :=
    inferInstanceAs (CompactSpace W.analyticSpace)
  have hp : IsProperMap p := p.hom.continuous.isProperMap
  let R : Set W.analyticSpace := range (schemeComplexPoints.map i)
  have hR : R = {x | ∀ k, x ∉ D.analyticComponent k} := by
    ext x
    change x ∈ range (schemeComplexPoints.map i) ↔ _
    rw [schemeComplexPoints.range_map_of_isOpenImmersion]
    change x.underlying ∈ range i.left ↔ ∀ k, x.underlying ∉ range (D.inclusion k).left
    have h := Iff.of_eq (congrArg (fun Z : Set W.carrier => x.underlying ∈ Z) D.boundary)
    change (x.underlying ∉ range i.left) ↔ x.underlying ∈ ⋃ k, range (D.inclusion k).left at h
    simp only [mem_iUnion] at h
    tauto
  have hLocal (s : S) (hs : s ∈ V) (N : Opens S) (hsN : s ∈ N) :
      ∃ T : Opens S, s ∈ T ∧ T ≤ N ⊓ V ∧ ContractibleSpace T ∧
        Nonempty (StratifiedProductChart p R s T) := by
    obtain ⟨a,ha⟩ := exists_projectiveLineAffineParameterChart s.underlying
    have hsU : s.underlying ∈ U := by rwa [hV] at hs
    have hD (q : Finset (Fin D.count)) (hq : q.Nonempty) (k : Fin (D.intersections q hq).count) :
        let L := D.intersections q hq
        let π : (L.piece k).toOver ⟶ W.toOver := Over.homMk
          (L.inclusion k ≫ (divisorIntersectionIdeal D.component D.inclusion q).subschemeι) (L.overBase k)
        Smooth ((π ≫ f).left ∣_ U) ∨ Disjoint (range (π ≫ f).left) (U : Set _) := by
      let L := D.intersections q hq
      let π : (L.piece k).toOver ⟶ W.toOver := Over.homMk
        (L.inclusion k ≫ (divisorIntersectionIdeal D.component D.inclusion q).subschemeι) (L.overBase k)
      obtain ⟨_,h₁,h₂⟩ := hStrata q hq k
      by_cases h : DenseRange (π ≫ f).left
      · exact Or.inl (h₁ h)
      · exact Or.inr (h₂ h)
    rw [hR]
    exact D.exists_stratifiedProduct_in_chart f (projectiveLineAffineParameterChart a) hp U
      (N ⊓ V) s ⟨hsN,hs⟩ hsU ha hS hD
  let b := V.inclusion'
  let a := ((Opens.map p).obj V).inclusion'
  have ha : IsEmbedding a := ((Opens.map p).obj V).isOpenEmbedding.isEmbedding
  have hb : IsOpenEmbedding b := V.isOpenEmbedding
  have hComp : a ≫ p = pV ≫ b := by ext x; rfl
  have hRange : range a = p ⁻¹' range b := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨pV y,congrArg p hy⟩
    · rintro ⟨y,hy⟩
      have hy' : y.val = p x := hy
      have hx : p x ∈ V := hy' ▸ y.property
      exact ⟨⟨x,hx⟩,rfl⟩
  have hBasis : ContractibleProductChartBasis pV :=
    ContractibleProductChartBasis.of_open_baseChange_on a b ha hb hComp hRange (fun s hs N hN => by
      have hsV : s ∈ V := by obtain ⟨y,rfl⟩ := hs; exact y.property
      obtain ⟨T,hT,hTN,hCon,⟨C⟩⟩ := hLocal s hsV N hN
      let _ := hCon
      refine ⟨T,hT,hTN.trans inf_le_left,isPreconnected_iff_preconnectedSpace.mpr inferInstance,?_⟩
      exact fun _ hy => C.nonempty_bettiChart hy)
  refine ⟨hBasis,?_,?_⟩
  · let pR := markedProjection p R
    let O := (Opens.map a).obj (⟨R,(schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion i).isOpen_range⟩)
    let q : TopCat.of O ⟶ TopCat.of V := O.inclusion' ≫ pV
    change ContractibleProductChartBasis q
    let c : TopCat.of O ⟶ TopCat.of R := TopCat.ofHom
      ⟨fun x => ⟨x.val.val,x.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have hc : IsEmbedding c := by
      apply IsEmbedding.of_comp (g := (Subtype.val : R → W.analyticSpace)) _ continuous_subtype_val
      · change IsEmbedding (fun x : O => x.val.val)
        exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
      · exact c.hom.continuous
    have hCom : c ≫ pR = q ≫ b := by ext x; rfl
    have hRng : range c = pR ⁻¹' range b := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨pV y.val,rfl⟩
      · rintro ⟨y,hy⟩
        refine ⟨⟨⟨x.val,?_⟩,x.property⟩,Subtype.ext rfl⟩
        change p x.val ∈ V
        have hy' : y.val = p x.val := hy
        exact hy' ▸ y.property
    exact ContractibleProductChartBasis.of_open_baseChange_on c b hc hb hCom hRng (fun s hs N hN => by
      have hsV : s ∈ V := by obtain ⟨y,rfl⟩ := hs; exact y.property
      obtain ⟨T,hT,hTN,hCon,⟨C⟩⟩ := hLocal s hsV N hN
      let _ := hCon
      refine ⟨T,hT,hTN.trans inf_le_left,isPreconnected_iff_preconnectedSpace.mpr inferInstance,?_⟩
      exact fun _ hy => C.restrictMarked.nonempty_bettiChart hy)
  · intro s
    obtain ⟨T,hT,hSub,_,⟨C⟩⟩ := hLocal s.val s.property ⊤ (by trivial)
    let T' := (Opens.map V.inclusion').obj T
    have hCV := C.restrictOpenBase p V (hSub.trans inf_le_right)
    refine ⟨T',hT,⟨hCV.homeomorph,hCV.projection,fun _ => iff_of_true (mem_univ _) (mem_univ _)⟩⟩

#print axioms projectiveSNCIsotopy_proved

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
