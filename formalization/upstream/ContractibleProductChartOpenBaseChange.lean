import MumfordUpstream.ProjectiveCurveSNCProductCharts

/-! Product charts pull back to open restrictions of the base. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Set TopologicalSpace Topology
open Mumford.FiberBettiStalk

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private def subtypeHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (j : X → Y) (hj : IsEmbedding j) (U : Set Y) (hU : U ⊆ range j) :
    {x : X // j x ∈ U} ≃ₜ U := by
  let e : {x : X // j x ∈ U} ≃ U := Equiv.ofBijective (fun x => ⟨j x.1,x.2⟩) ⟨
    fun _ _ h => Subtype.ext (hj.injective (congrArg Subtype.val h)),
    fun y => by
      obtain ⟨x,hx⟩ := hU y.2
      exact ⟨⟨x,hx ▸ y.2⟩,Subtype.ext hx⟩⟩
  refine ⟨e,(hj.continuous.comp continuous_subtype_val).subtype_mk _,?_⟩
  have hInv : Continuous (fun y : U => (e.symm y).1) := hj.isInducing.continuous_iff.mpr (by
    convert (continuous_subtype_val : Continuous (Subtype.val : U → Y)) using 1
    ext y
    exact congrArg Subtype.val (e.apply_symm_apply y))
  exact (hInv.subtype_mk fun y => (e.symm y).2).congr (fun y => (Subtype.eta _ _).symm)

/-- Transport a basis of product charts through a Cartesian square of open
embeddings. The chart over a point uses the map of its actual fibres. -/
theorem ContractibleProductChartBasis.of_open_baseChange_on
    {X X' S S' : TopCat.{0}} {f : X ⟶ S} {f' : X' ⟶ S'}
    (a : X' ⟶ X) (b : S' ⟶ S) (ha : IsEmbedding a) (hb : IsOpenEmbedding b)
    (comm : a ≫ f = f' ≫ b) (hRange : range a = f ⁻¹' range b)
    (h : ∀ (s : S), s ∈ range b →
      ∀ (V : Opens S), s ∈ V → ∃ (U : Opens S), s ∈ U ∧ U ≤ V ∧
        _root_.IsPreconnected (U : Set S) ∧ ∀ y (hy : y ∈ U), Nonempty (ProductChart f y U hy)) :
    ContractibleProductChartBasis f' := by
  intro s V hs
  let W : Opens S := ⟨b '' V, hb.isOpenMap V V.isOpen⟩
  obtain ⟨U,hsU,hUW,hU,hProd⟩ := h (b s) (mem_range_self s) W ⟨s,hs,rfl⟩
  let L := (Opens.map b).obj U
  have hL : L ≤ V := by
    intro v hv
    obtain ⟨w,hw,hvw⟩ := hUW hv
    exact hb.injective hvw ▸ hw
  have hUr : (U : Set S) ⊆ range b := fun x hx => image_subset_range b V (hUW hx)
  let eₛ : L ≃ₜ U := subtypeHomeomorph b hb.isEmbedding U hUr
  have hLConn : _root_.IsPreconnected (L : Set S') := by
    rw [_root_.isPreconnected_iff_preconnectedSpace] at hU ⊢
    let : PreconnectedSpace U := hU
    refine ⟨?_⟩
    have hImage := isPreconnected_univ.image eₛ.symm eₛ.symm.continuous.continuousOn
    simpa only [image_univ,eₛ.symm.surjective.range_eq] using hImage
  refine ⟨L,hsU,hL,hLConn,?_⟩
  intro y hy
  obtain ⟨C⟩ := hProd (b y) hy
  have hc (x : X') : f (a x) = b (f' x) := ConcreteCategory.congr_hom comm x
  let F := fiberSpace f (b y)
  let F' := fiberSpace f' y
  have hF : ({x : X | f x = b y} : Set X) ⊆ range a := by
    intro x hx
    rw [hRange]
    exact ⟨y,hx.symm⟩
  let eF : F' ≃ₜ F :=
    ((Homeomorph.refl X').subtype (fun x => by
      change f' x = y ↔ f (a x) = b y
      rw [hc]
      exact hb.injective.eq_iff.symm)).trans (subtypeHomeomorph a ha _ hF)
  let T := (Opens.map f).obj U
  let T' := (Opens.map f').obj L
  have hT : (T : Set X) ⊆ range a := by
    intro x hx
    rw [hRange]
    exact hUr hx
  let eT : T' ≃ₜ T :=
    ((Homeomorph.refl X').subtype (fun x => by
      change b (f' x) ∈ U ↔ f (a x) ∈ U
      rw [hc])).trans (subtypeHomeomorph a ha T hT)
  let E : TopCat.of (L × F') ≅ TopCat.of (U × F) := TopCat.isoOfHomeo (eₛ.prodCongr eF)
  let G : TopCat.of T' ≅ TopCat.of T := TopCat.isoOfHomeo eT
  let d : ContinuousMap.Homotopy (.const L ⟨y,hy⟩) (.id L) := by
    refine ⟨⟨fun w => eₛ.symm (C.contraction (w.1,eₛ w.2)),?_⟩,?_,?_⟩
    · exact eₛ.symm.continuous.comp (C.contraction.toContinuousMap.continuous.comp
        (continuous_fst.prodMk (eₛ.continuous.comp continuous_snd)))
    · intro x
      change eₛ.symm (C.contraction (0,eₛ x)) = ⟨y,hy⟩
      exact (congrArg eₛ.symm (C.contraction.map_zero_left (eₛ x))).trans
        (eₛ.symm_apply_apply ⟨y,hy⟩)
    · intro x
      change eₛ.symm (C.contraction (1,eₛ x)) = x
      exact (congrArg eₛ.symm (C.contraction.map_one_left (eₛ x))).trans (eₛ.symm_apply_apply x)
  refine ⟨⟨E ≪≫ C.homeomorphism ≪≫ G.symm,d,?_⟩⟩
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  change eT.symm (C.homeomorphism.hom (eₛ ⟨y,hy⟩,eF x)) = ⟨x.val,_⟩
  apply eT.injective
  rw [eT.apply_symm_apply]
  exact ConcreteCategory.congr_hom C.overFiber (eF x)

theorem ContractibleProductChartBasis.of_open_baseChange
    {X X' S S' : TopCat.{0}} {f : X ⟶ S} {f' : X' ⟶ S'}
    (a : X' ⟶ X) (b : S' ⟶ S) (ha : IsEmbedding a) (hb : IsOpenEmbedding b)
    (comm : a ≫ f = f' ≫ b) (hRange : range a = f ⁻¹' range b)
    (h : ContractibleProductChartBasis f) : ContractibleProductChartBasis f' :=
  ContractibleProductChartBasis.of_open_baseChange_on a b ha hb comm hRange (fun s _ => h s)

#print axioms ContractibleProductChartBasis.of_open_baseChange_on
#print axioms ContractibleProductChartBasis.of_open_baseChange

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
