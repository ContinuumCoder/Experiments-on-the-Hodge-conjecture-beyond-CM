import MumfordUpstream.CurveFibreClassCartesianContinuation
import Mathlib.Topology.Covering.Basic

/-! The connected components of the fibres of a locally product map
form the actual finite covering of the base. -/

namespace MumfordUpstream

open CategoryTheory Set TopologicalSpace Topology
open Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open MumfordUpstream.StratifiedProductFiber

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {X S : TopCat.{0}} (f : X ⟶ S)

/-- The fibre over a parameter records the connected components of the
actual fibre, with the quotient topology supplied by the total space. -/
def FibreComponents := Σ s : S, ConnectedComponents (fiberSpace f s)

private def toComponents (x : X) : FibreComponents f := ⟨f x, ⟦(⟨x,rfl⟩ : fiberSpace f (f x))⟧⟩

instance : TopologicalSpace (FibreComponents f) := .coinduced (toComponents f) inferInstance

private theorem toComponents_surjective : Function.Surjective (toComponents f) := by
  rintro ⟨s,c⟩
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  refine ⟨x.val,?_⟩
  obtain ⟨x,hx⟩ := x
  subst s
  rfl

private theorem toComponents_isQuotientMap : IsQuotientMap (toComponents f) :=
  (isQuotientMap_iff _).mpr ⟨⟨rfl⟩,toComponents_surjective f⟩

private def toBase (x : FibreComponents f) : S := x.1

private theorem toBase_continuous : Continuous (toBase f) :=
  (toComponents_isQuotientMap f).continuous_iff.mpr f.hom.continuous

/-- Every point in the total space determines the component of its fibre. -/
def fibreComponentMap : X ⟶ TopCat.of (FibreComponents f) :=
  TopCat.ofHom ⟨toComponents f,(toComponents_isQuotientMap f).continuous⟩

/-- The component projection to the original parameter. -/
def fibreComponentProjection : TopCat.of (FibreComponents f) ⟶ S :=
  TopCat.ofHom ⟨toBase f,toBase_continuous f⟩

theorem fibreComponentMap_over : fibreComponentMap f ≫ fibreComponentProjection f = f := by
  ext x
  rfl

private def connectedCongr {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    ConnectedComponents A ≃ ConnectedComponents B :=
  { toFun := e.continuous.connectedComponentsMap
    invFun := e.symm.continuous.connectedComponentsMap
    left_inv := fun x => by
      obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe x
      change ⟦e.symm (e a)⟧ = ⟦a⟧
      rw [e.symm_apply_apply]
    right_inv := fun x => by
      obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe x
      change ⟦e (e.symm a)⟧ = ⟦a⟧
      rw [e.apply_symm_apply] }

variable {s : S} {V : Opens S} (C : StratifiedProductChart f Set.univ s V)

private def componentProductEquiv :
    V × ConnectedComponents (fiberSpace f s) ≃ (toBase f ⁻¹' (V : Set S)) :=
  { toFun := fun z => ⟨⟨z.1.val,connectedCongr (C.fibreHomeomorph z.1.property) z.2⟩,z.1.property⟩
    invFun := fun z => (⟨z.val.1,z.property⟩,(connectedCongr (C.fibreHomeomorph z.property)).symm z.val.2)
    left_inv := by rintro ⟨⟨v,hv⟩,z⟩; exact Prod.ext rfl ((connectedCongr _).symm_apply_apply z)
    right_inv := by rintro ⟨⟨v,z⟩,hv⟩; exact Subtype.ext (congrArg (Sigma.mk v) ((connectedCongr _).apply_symm_apply z)) }

private def localComponentQuotient :
    (f ⁻¹' (V : Set S)) → (toBase f ⁻¹' (V : Set S)) :=
  fun x => ⟨toComponents f x.val,x.property⟩

private theorem localComponentQuotient_isQuotientMap :
    IsQuotientMap (localComponentQuotient (f := f) (V := V)) :=
  (toComponents_isQuotientMap f).restrictPreimage_isOpen (V.isOpen.preimage (toBase_continuous f))

private theorem componentClass_sigma_eq {x : X} {t : S} (h : f x = t) :
    (⟨t,⟦(⟨x,h⟩ : fiberSpace f t)⟧⟩ : FibreComponents f) = toComponents f x := by
  subst t
  rfl

theorem fibreComponentMap_apply {s : S} (x : fiberSpace f s) :
    fibreComponentMap f x.val = (⟨s,⟦x⟧⟩ : FibreComponents f) :=
  (componentClass_sigma_eq f x.property).symm

/-- The quotient to fibre components on the inverse image of a base open. -/
def fibreComponentOpenMap (U : Opens S) :
    C((Opens.map f).obj U, (Opens.map (fibreComponentProjection f)).obj U) :=
  ⟨localComponentQuotient (f := f) (V := U), (localComponentQuotient_isQuotientMap f).continuous⟩

theorem fibreComponentOpenMap_isQuotientMap (U : Opens S) :
    IsQuotientMap (fibreComponentOpenMap f U) := localComponentQuotient_isQuotientMap f

private theorem componentProductEquiv_comm :
    componentProductEquiv f C ∘ Prod.map id (ConnectedComponents.mk : fiberSpace f s → _) =
      localComponentQuotient (f := f) (V := V) ∘ C.homeomorph := by
  funext z
  obtain ⟨u,y⟩ := z
  have h := C.projection (u,y)
  apply Subtype.ext
  exact componentClass_sigma_eq f h

private def componentProductHomeomorph [LocallyConnectedSpace (fiberSpace f s)] :
    V × ConnectedComponents (fiberSpace f s) ≃ₜ (toBase f ⁻¹' (V : Set S)) := by
  let e := componentProductEquiv f C
  let k := (ConnectedComponents.mk : fiberSpace f s → ConnectedComponents (fiberSpace f s))
  have hₖ : IsOpenQuotientMap k := IsOpenQuotientMap.of_isOpenMap_isQuotientMap
    (fun _ _ => isOpen_discrete _) ConnectedComponents.isQuotientMap_coe
  have hq : IsQuotientMap (e : _ → _) := by
    apply IsQuotientMap.of_comp_isQuotientMap (IsOpenQuotientMap.id.prodMap hₖ).isQuotientMap
    rw [componentProductEquiv_comm f C]
    exact (localComponentQuotient_isQuotientMap f).comp C.homeomorph.isQuotientMap
  refine ⟨e,hq.continuous,hq.continuous_iff.mpr ?_⟩
  change Continuous (e.symm ∘ e)
  have he : e.symm ∘ e = id := funext e.symm_apply_apply
  rw [he]
  exact continuous_id

/-- Local product charts descend to a finite covering by the connected
components of the compact, locally connected fibres. -/
theorem fibreComponentProjection_isCoveringMap
    (h : HasBasePreservingProductCharts f) [∀ s : S, LocallyConnectedSpace (fiberSpace f s)] :
    IsCoveringMap (fibreComponentProjection f) := by
  intro s
  obtain ⟨V,hs,⟨C⟩⟩ := h s
  have hc : IsEvenlyCovered (toBase f) s (ConnectedComponents (fiberSpace f s)) := by
    refine ⟨inferInstance,V,hs,V.isOpen,V.isOpen.preimage (toBase_continuous f),
      (componentProductHomeomorph f C).symm,?_⟩
    intro x
    change ((componentProductEquiv f C).symm x).1.val = x.val.1
    rfl
  exact hc.to_isEvenlyCovered_preimage

theorem fibreComponentProjection_finite_fibres
    [∀ s : S, LocallyConnectedSpace (fiberSpace f s)] [∀ s : S, CompactSpace (fiberSpace f s)]
    (s : S) : ((fibreComponentProjection f) ⁻¹' ({s} : Set S)).Finite := by
  let e : ConnectedComponents (fiberSpace f s) ≃ (toBase f ⁻¹' ({s} : Set S)) :=
    Equiv.ofBijective (fun c => ⟨⟨s,c⟩,rfl⟩) (by
      constructor
      · intro a b hab
        change (⟨⟨s,a⟩,rfl⟩ : toBase f ⁻¹' ({s} : Set S)) = ⟨⟨s,b⟩,rfl⟩ at hab
        have h : (Sigma.mk s a : FibreComponents f) = Sigma.mk s b := congrArg Subtype.val hab
        exact eq_of_heq ((Sigma.ext_iff.mp h).2)
      · rintro ⟨⟨t,c⟩,ht⟩
        change t = s at ht
        subst t
        exact ⟨c,rfl⟩)
  let _ : Finite (toBase f ⁻¹' ({s} : Set S)) := Finite.of_equiv (ConnectedComponents (fiberSpace f s)) e
  change (toBase f ⁻¹' ({s} : Set S)).Finite
  exact Set.toFinite _

#print axioms fibreComponentProjection_isCoveringMap
#print axioms fibreComponentProjection_finite_fibres

end

end MumfordUpstream

