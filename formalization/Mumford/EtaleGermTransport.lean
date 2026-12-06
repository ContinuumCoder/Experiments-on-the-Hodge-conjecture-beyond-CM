import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Topology.Sheaves.EtaleSpace
import Mumford.CoveringPathTransport

/-! Continuation of ordinary stalks by lifting paths in their étalé space. -/

namespace Mumford.EtaleGermTransport

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf Filter Set
open Mumford.CoveringPathTransport
open scoped Topology unitInterval

noncomputable section

private abbrev Q := ModuleCat.{0} ℚ

variable {X : TopCat.{0}} {F G : X.Presheaf Q}

def etaleMap (f : F ⟶ G) (x : F.EtaleSpace) : G.EtaleSpace :=
  ⟨x.base, ((stalkFunctor Q x.base).map f) x.germ⟩

theorem continuous_etaleMap (f : F ⟶ G) : Continuous (etaleMap f) := by
  rw [continuous_iff_continuousAt]
  intro z
  change Tendsto (etaleMap f) (𝓝 z) (𝓝 (etaleMap f z))
  conv => arg 3; rw [nhds_generateFrom]
  simp only [tendsto_iInf, mem_ofPred_eq, tendsto_principal]
  rintro _ ⟨hz, U, s, rfl⟩
  rcases hz with ⟨hzU,hzs⟩
  obtain ⟨V,hVU,hzV,t,ht⟩ := F.exists_le_germ_eq z.germ hzU
  have h : G.germ V z.base hzV (f.app (op V) t) = G.germ U z.base hzU s := by
    rw [← stalkFunctor_map_germ_apply, ht]
    exact hzs
  obtain ⟨W,hzW,iWV,iWU,hEq⟩ := G.germ_eq _ _ _ _ _ h
  let tW := F.map iWV.op t
  have htW : F.germ W z.base hzW tW = z.germ := by
    rw [germ_res_apply]
    exact ht
  filter_upwards [z.eventually_nhds hzW tW htW] with w hw
  rcases hw with ⟨hwW,hwG⟩
  refine ⟨iWU.le hwW,?_⟩
  change ((stalkFunctor Q w.base).map f) w.germ = _
  rw [hwG, stalkFunctor_map_germ_apply]
  have hNat : f.app (op W) tW = G.map iWV.op (f.app (op V) t) :=
    (ConcreteCategory.congr_hom (f.naturality iWV.op) t)
  rw [hNat,hEq,germ_res_apply]
  rfl

private theorem covering_monodromy_natural {Y E D : Type*} [TopologicalSpace Y]
    [TopologicalSpace E] [TopologicalSpace D] {g : E → Y} {h : D → Y}
    (hg : IsCoveringMap g) (hh : IsCoveringMap h) (f : C(E,D)) (hf : ∀ e, h (f e) = g e)
    {s t : Y} (γ : Path.Homotopic.Quotient s t) (e : g ⁻¹' {s}) :
    f (transport hg γ e).val =
      (transport hh γ ⟨f e.val,(hf e.val).trans e.property⟩).val := by
  obtain ⟨p⟩ := γ
  have h0 : p 0 = g e.val := p.source.trans e.property.symm
  let l := hg.liftPath p e.val h0
  have hl : g ∘ l = p := hg.liftPath_lifts p e.val h0
  have hl0 : l 0 = e.val := hg.liftPath_zero p e.val h0
  have hf' : h ∘ f.comp l = p := funext fun t => (hf (l t)).trans (congrFun hl t)
  have hs : f.comp l 0 = f e.val := congrArg f hl0
  change f (transport hg (Path.Homotopic.Quotient.mk p) e).val =
    (transport hh (Path.Homotopic.Quotient.mk p) ⟨f e.val,(hf e.val).trans e.property⟩).val
  rw [transport_eq_apply_one hg hl hl0, transport_eq_apply_one hh hf' hs]
  rfl

/-- The ordinary stalk is the fibre of the associated étalé space. -/
def stalkEquivFibre (F : X.Presheaf Q) (s : X) :
    ToType (F.stalk s) ≃ (EtaleSpace.base (F := F) ⁻¹' {s}) where
  toFun a := ⟨⟨s,a⟩,rfl⟩
  invFun e := (show e.val.base = s from e.property) ▸ e.val.germ
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨x,a⟩,h⟩
    change x = s at h
    subst x
    rfl

/-- Continuation of actual stalk elements is covering-space monodromy. -/
def germAlong (F : X.Presheaf Q) (hF : IsCoveringMap (EtaleSpace.base (F := F)))
    {s t : X} (γ : Path.Homotopic.Quotient s t) (a : F.stalk s) : F.stalk t :=
  (stalkEquivFibre F t).symm (transport hF γ (stalkEquivFibre F s a))

theorem germAlong_refl (F : X.Presheaf Q) (hF : IsCoveringMap (EtaleSpace.base (F := F)))
    (s : X) (a : F.stalk s) : germAlong F hF (Path.Homotopic.Quotient.refl s) a = a := by
  unfold germAlong
  rw [transport_refl]
  exact (stalkEquivFibre F s).symm_apply_apply a

theorem germAlong_trans (F : X.Presheaf Q) (hF : IsCoveringMap (EtaleSpace.base (F := F)))
    {s t u : X} (γ : Path.Homotopic.Quotient s t) (η : Path.Homotopic.Quotient t u)
    (a : F.stalk s) :
    germAlong F hF (γ.trans η) a = germAlong F hF η (germAlong F hF γ a) := by
  unfold germAlong
  rw [transport_trans, Equiv.apply_symm_apply]

theorem germAlong_natural (f : F ⟶ G) (hF : IsCoveringMap (EtaleSpace.base (F := F)))
    (hG : IsCoveringMap (EtaleSpace.base (F := G))) {s t : X}
    (γ : Path.Homotopic.Quotient s t) (a : F.stalk s) :
    ((stalkFunctor Q t).map f) (germAlong F hF γ a) =
      germAlong G hG γ (((stalkFunctor Q s).map f) a) := by
  let φ : C(F.EtaleSpace,G.EtaleSpace) := ⟨etaleMap f,continuous_etaleMap f⟩
  have h := covering_monodromy_natural hF hG φ (fun _ => rfl) γ (stalkEquivFibre F s a)
  let e := transport hF γ (stalkEquivFibre F s a)
  apply (stalkEquivFibre G t).injective
  apply Subtype.ext
  unfold germAlong
  rw [Equiv.apply_symm_apply]
  have he := (stalkEquivFibre F t).apply_symm_apply e
  change φ ((stalkEquivFibre F t ((stalkEquivFibre F t).symm e)).val) = _
  rw [he]
  exact h

/-- Continuation preserves the germs of a single section on a trivializing open. -/
theorem germAlong_local_section (F : X.Presheaf Q) (cov : IsCoveringMap (EtaleSpace.base (F := F)))
    (U : Opens X) (hU : ∀ x (hx : x ∈ U), Function.Bijective (F.germ U x hx))
    {s t : U} (γ : Path.Homotopic.Quotient s t) (a : F.obj (op U)) :
    germAlong F cov (γ.map U.inclusion'.hom) (F.germ U s.val s.property a) =
      F.germ U t.val t.property a := by
  let i : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  change germAlong F cov (γ.map i) (F.germ U s.val s.property a) = F.germ U t.val t.property a
  let chart := EtaleSpace.homeomorph U hU s.val s.property
  let value : WithDiscreteTopology (ToType (F.stalk s.val)) :=
    .toTopology ⊥ (F.germ U s.val s.property a)
  let k : C(U,F.EtaleSpace) := ⟨fun y => (chart.symm (y,value)).val,
    continuous_subtype_val.comp (chart.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hk (y : U) : k y = ⟨y.val,F.germ U y.val y.property a⟩ := by
    change (⟨y.val, F.germ U y.val y.property
      (Function.surjInv (hU s.val s.property).surjective (F.germ U s.val s.property a))⟩ : F.EtaleSpace) = _
    rw [Function.leftInverse_surjInv (hU s.val s.property)]
  obtain ⟨p⟩ := γ
  let L := k.comp p.toContinuousMap
  let P : Path s.val t.val := p.map continuous_subtype_val
  have hL : EtaleSpace.base ∘ L = P := by
    funext u
    change (k (p u)).base = (p u).val
    rw [hk]
  have h0 : L 0 = (stalkEquivFibre F s.val (F.germ U s.val s.property a)).val := by
    change k (p 0) = _
    rw [p.source, hk]
    rfl
  have h1 : L 1 = (stalkEquivFibre F t.val (F.germ U t.val t.property a)).val := by
    change k (p 1) = _
    rw [p.target, hk]
    rfl
  change germAlong F cov (Path.Homotopic.Quotient.mk P) (F.germ U s.val s.property a) = _
  apply (stalkEquivFibre F t.val).injective
  apply Subtype.ext
  unfold germAlong
  rw [Equiv.apply_symm_apply]
  exact (transport_eq_apply_one cov hL h0).trans h1

#print axioms germAlong_local_section

#print axioms continuous_etaleMap
#print axioms germAlong_refl
#print axioms germAlong_trans
#print axioms germAlong_natural

end

end Mumford.EtaleGermTransport
