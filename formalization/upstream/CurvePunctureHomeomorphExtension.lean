import MumfordUpstream.CurveFinitePunctures
import MumfordUpstream.CyclicPeriodPunctureLimit
import Mathlib.Topology.DenseEmbedding

/-! Homeomorphisms of open curves extend across finite sets of punctures
using their connected neighbourhoods. -/

namespace MumfordUpstream.CurveFinitePunctures

open CategoryTheory Filter Set TopologicalSpace Topology
open Mumford.CyclicPeriodField Mumford.CurveConstantExtension

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
  [CompactSpace X] [CompactSpace Y] (U : Opens X) (V : Opens Y)

omit [T2Space X] [CompactSpace X] in
/-- A nonempty connected inverse image in arbitrarily small neighborhoods
forces the open inclusion to have dense image. -/
theorem dense_of_connectedPreimageBasis (U : Opens X)
    (hU : HasConnectedPreimageBasis U.inclusion') : Dense (U : Set X) := by
  rw [dense_iff_inter_open]
  intro S hS hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨W,_,hWS,_,_,⟨u⟩⟩ := hU x ⟨S,hS⟩ hx
  exact ⟨u.val.val, hWS u.property, u.val.property⟩

omit [T2Space Y] [CompactSpace X] [CompactSpace Y] in
private theorem mapClusterPt_homeomorph_missing (e : U ≃ₜ V)
    {x : X} (hx : x ∉ U) {y : Y}
    (hy : MapClusterPt y (comap (Subtype.val : U → X) (𝓝 x))
      (Subtype.val ∘ e)) : y ∉ V := by
  intro hyV
  let u := e.symm ⟨y,hyV⟩
  have hne : x ≠ u.val := fun h => hx (h ▸ u.property)
  obtain ⟨A,B,hA,hB,hxA,huB,hAB⟩ := t2_separation hne
  let S : Set V := e.symm ⁻¹' (Subtype.val ⁻¹' B)
  let T : Set Y := Subtype.val '' S
  have hT : IsOpen T := V.isOpen.isOpenMap_subtype_val _
    (hB.preimage (continuous_subtype_val.comp e.symm.continuous))
  have hyT : y ∈ T := ⟨⟨y,hyV⟩, huB, rfl⟩
  have hEventually : ∀ᶠ v : U in comap (Subtype.val : U → X) (𝓝 x), v.val ∈ A :=
    preimage_mem_comap (hA.mem_nhds hxA)
  obtain ⟨v,⟨w,hwS,hw⟩,hvA⟩ :=
    ((hy.frequently (hT.mem_nhds hyT)).and_eventually hEventually).exists
  have hew : w = e v := Subtype.ext hw
  have hvB : v.val ∈ B := by
    change (e.symm w).val ∈ B at hwS
    rwa [hew,e.symm_apply_apply] at hwS
  exact (Set.disjoint_left.mp hAB) hvA hvB

omit [CompactSpace X] in
private theorem exists_continuous_extension (e : U ≃ₜ V)
    (hU : HasConnectedPreimageBasis U.inclusion') (hVfin : (V : Set Y)ᶜ.Finite) :
    ∃ F : X → Y, Continuous F ∧ ∀ x : U, F x.val = (e x).val := by
  let f : U → Y := Subtype.val ∘ e
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  have hD := dense_of_connectedPreimageBasis U hU
  have hLim (x : X) : ∃ y : Y, Tendsto f (comap (Subtype.val : U → X) (𝓝 x)) (𝓝 y) := by
    by_cases hx : x ∈ U
    · let u : U := ⟨x,hx⟩
      have hSource : 𝓝 u = comap (Subtype.val : U → X) (𝓝 x) :=
        hD.isDenseInducing_val.nhds_eq_comap u
      exact ⟨f u, hf.continuousAt.tendsto.mono_left hSource.ge⟩
    let B (W : Opens X) : Set U := Subtype.val ⁻¹' (W : Set X)
    let P (W : Opens X) : Prop :=
      x ∈ W ∧ PreconnectedSpace ((Opens.map U.inclusion').obj W)
    have hBasis : (comap (Subtype.val : U → X) (𝓝 x)).HasBasis P B := by
      apply ((nhds_basis_opens x).comap (Subtype.val : U → X)).to_hasBasis
      · intro S hS
        obtain ⟨W,hxW,hWS,_,hconn,_⟩ := hU x ⟨S,hS.2⟩ hS.1
        exact ⟨W,⟨hxW,hconn⟩,preimage_mono hWS⟩
      · intro W hW
        exact ⟨W,⟨hW.1,W.isOpen⟩,subset_rfl⟩
    let : NeBot (comap (Subtype.val : U → X) (𝓝 x)) := hD.isDenseInducing_val.comap_nhds_neBot x
    have hFinite : {y | MapClusterPt y (comap (Subtype.val : U → X) (𝓝 x)) f}.Finite :=
      hVfin.subset fun _ hy => mapClusterPt_homeomorph_missing U V e hx hy
    have hConnected (W : Opens X) (hW : P W) : IsPreconnected (f '' B W) := by
      have hPre : IsPreconnected (B W) := isPreconnected_iff_preconnectedSpace.mpr hW.2
      exact hPre.image f hf.continuousOn
    obtain ⟨y,hy,_⟩ := existsUnique_limit_of_connected_basis_of_finite_cluster hBasis hFinite hConnected
    exact ⟨y,hy⟩
  exact ⟨hD.extend f, hD.continuous_extend hLim, hD.extend_eq hf⟩

/-- The homeomorphism between the unpunctured opens extends to the whole
compact curves. The two extensions are inverse by density. -/
theorem exists_compactHomeomorph_extend (e : U ≃ₜ V)
    (hU : HasConnectedPreimageBasis U.inclusion') (hV : HasConnectedPreimageBasis V.inclusion')
    (hUfin : (U : Set X)ᶜ.Finite) (hVfin : (V : Set Y)ᶜ.Finite) :
    ∃ E : X ≃ₜ Y, ∀ x : U, E x.val = (e x).val := by
  obtain ⟨F,hF,hFe⟩ := exists_continuous_extension U V e hU hVfin
  obtain ⟨G,hG,hGe⟩ := exists_continuous_extension V U e.symm hV hUfin
  have hLeft : Function.LeftInverse G F := by
    have hD := dense_of_connectedPreimageBasis U hU
    have hFG : hD.extend (Subtype.val : U → X) = G ∘ F := hD.extend_unique (by
      intro u
      change G (F u.val) = u.val
      rw [hFe u, hGe (e u), e.symm_apply_apply]) (hG.comp hF)
    have hId : hD.extend (Subtype.val : U → X) = id :=
      hD.extend_unique (fun _ => rfl) continuous_id
    exact fun x => congrFun (hFG.symm.trans hId) x
  have hRight : Function.RightInverse G F := by
    have hD := dense_of_connectedPreimageBasis V hV
    have hGF : hD.extend (Subtype.val : V → Y) = F ∘ G := hD.extend_unique (by
      intro v
      change F (G v.val) = v.val
      rw [hGe v, hFe (e.symm v), e.apply_symm_apply]) (hF.comp hG)
    have hId : hD.extend (Subtype.val : V → Y) = id :=
      hD.extend_unique (fun _ => rfl) continuous_id
    exact fun y => congrFun (hGF.symm.trans hId) y
  exact ⟨⟨⟨F,G,hLeft,hRight⟩,hF,hG⟩,hFe⟩

#print axioms exists_compactHomeomorph_extend

end

end MumfordUpstream.CurveFinitePunctures
