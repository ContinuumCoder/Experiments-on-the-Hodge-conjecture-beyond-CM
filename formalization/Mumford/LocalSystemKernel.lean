import Mumford.SimplyConnectedLocalSheaf
import Mumford.DeligneIntersectionComplex
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Sheaves.Skyscraper

/-! # Kernels of rational local systems -/

namespace Mumford.LocalSystemKernel

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.SimplyConnectedLocalSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasFiniteBiproducts (RationalSheaves X) := Abelian.hasFiniteBiproducts

private abbrev forgetS (X : TopCat.{0}) := sheafToPresheaf (Opens.grothendieckTopology X) Coeff
private abbrev presh {X : TopCat.{0}} (F : RationalSheaves X) : X.Presheaf Coeff := F.obj

private abbrev atOpen {X : TopCat.{0}} (U : Opens X) :=
  forgetS X ⋙ (evaluation (Opens X)ᵒᵖ Coeff).obj (op U)

private abbrev atStalk {X : TopCat.{0}} (x : X) := forgetS X ⋙ TopCat.Presheaf.stalkFunctor Coeff x

private theorem rationalPresheafStalkFiniteLimits {X : TopCat.{0}} (x : X) :
    PreservesFiniteLimits (TopCat.Presheaf.stalkFunctor Coeff x) := by
  let F : ((Opens X)ᵒᵖ ⥤ Coeff) ⥤ ((OpenNhds x)ᵒᵖ ⥤ Coeff) :=
    (Functor.whiskeringLeft _ _ _).obj (OpenNhds.inclusion x).op
  exact comp_preservesFiniteLimits F (colim : ((OpenNhds x)ᵒᵖ ⥤ Coeff) ⥤ _)

private def sectionToStalk {X : TopCat.{0}} (U : Opens X) (x : X) (hx : x ∈ U) : atOpen U ⟶ atStalk x where
  app F := (presh F).germ U x hx
  naturality _ _ u := (TopCat.Presheaf.stalkFunctor_map_germ U x hx u.hom).symm

private theorem germ_kernel_isIso {X : TopCat.{0}} {F G : RationalSheaves X} (u : F ⟶ G)
    (U : Opens X) (x : X) (hx : x ∈ U)
    (hF : IsIso ((presh F).germ U x hx)) (hG : IsIso ((presh G).germ U x hx)) :
    IsIso ((presh (kernel u)).germ U x hx) := by
  let P := atOpen U
  let Q := atStalk x
  let : PreservesFiniteLimits P := inferInstanceAs (PreservesFiniteLimits (atOpen U))
  let : PreservesFiniteLimits (TopCat.Presheaf.stalkFunctor Coeff x) := rationalPresheafStalkFiniteLimits (X := X) x
  let : PreservesFiniteLimits Q := comp_preservesFiniteLimits (forgetS X) (TopCat.Presheaf.stalkFunctor Coeff x)
  let : P.Additive := Functor.additive_of_preserves_binary_products P
  let : Q.Additive := Functor.additive_of_preserves_binary_products Q
  let t := sectionToStalk U x hx
  let p := PreservesKernel.iso P u
  let q := PreservesKernel.iso Q u
  let a : P.obj F ≅ Q.obj F := @asIso _ _ _ _ (t.app F) hF
  let b : P.obj G ≅ Q.obj G := @asIso _ _ _ _ (t.app G) hG
  let w := kernel.mapIso (P.map u) (Q.map u) a b (t.naturality u)
  let e := p ≪≫ w ≪≫ q.symm
  have he : t.app (kernel u) = e.hom := by
    apply (cancel_mono (Q.map (kernel.ι u))).mp
    change t.app (kernel u) ≫ Q.map (kernel.ι u) = (p.hom ≫ w.hom ≫ q.inv) ≫ Q.map (kernel.ι u)
    rw [← t.naturality]
    rw [Category.assoc, Category.assoc, PreservesKernel.iso_inv_ι, kernel.mapIso_hom, kernel.lift_ι,
      ← Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι]
    rfl
  change IsIso (t.app (kernel u))
  rw [he]
  infer_instance

private theorem germ_injective_on_preconnected {X : TopCat.{0}} (F : RationalSheaves X)
    (hF : HasLocalGermBasis F) (V : Opens X) [PreconnectedSpace V] (y : X) (hy : y ∈ V) :
    Function.Injective ((presh F).germ V y hy).hom := by
  intro s t heq
  let T : Set V := {z | (presh F).germ V z.val z.property s = (presh F).germ V z.val z.property t}
  have hloc (z : V) : ∃ U : Opens X, z.val ∈ U ∧ ∀ w : V, w.val ∈ U → (w ∈ T ↔ z ∈ T) := by
    obtain ⟨U, hzU, hUV, hU⟩ := hF z.val V z.property
    let r : U ⟶ V := homOfLE hUV
    have hEq (w : V) (hw : w.val ∈ U) : w ∈ T ↔ F.obj.map r.op s = F.obj.map r.op t := by
      change (presh F).germ V w.val w.property s = (presh F).germ V w.val w.property t ↔ _
      rw [← TopCat.Presheaf.germ_res_apply F.obj r w.val hw s,
        ← TopCat.Presheaf.germ_res_apply F.obj r w.val hw t]
      exact (hU w.val hw).injective.eq_iff
    exact ⟨U, hzU, fun w hw => (hEq w hw).trans (hEq z hzU).symm⟩
  have ho : IsOpen T := isOpen_iff_forall_mem_open.mpr fun z hz => by
    obtain ⟨U, hzU, hU⟩ := hloc z
    exact ⟨Subtype.val ⁻¹' (U : Set X), fun w hw => (hU w hw).2 hz,
      U.isOpen.preimage continuous_subtype_val, hzU⟩
  have hc : IsClosed T := isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun z hz => by
    obtain ⟨U, hzU, hU⟩ := hloc z
    exact ⟨Subtype.val ⁻¹' (U : Set X), fun w hw hwt => hz ((hU w hw).1 hwt),
      U.isOpen.preimage continuous_subtype_val, hzU⟩)
  have ht : T = Set.univ := (show IsClopen T from ⟨hc, ho⟩).eq_univ ⟨⟨y, hy⟩, heq⟩
  apply TopCat.Presheaf.section_ext F V s t
  intro z hz
  have hzT : (⟨z, hz⟩ : V) ∈ T := ht ▸ Set.mem_univ (⟨z, hz⟩ : V)
  exact hzT

private theorem germ_bijective_on_preconnected_subopen {X : TopCat.{0}} (F : RationalSheaves X)
    (hF : HasLocalGermBasis F) {U V : Opens X} [PreconnectedSpace V] (hVU : V ≤ U)
    (x : X) (hx : x ∈ V) (hU : Function.Surjective ((presh F).germ U x (hVU hx)).hom) :
    Function.Bijective ((presh F).germ V x hx).hom := by
  refine ⟨germ_injective_on_preconnected F hF V x hx, ?_⟩
  intro s
  obtain ⟨a, ha⟩ := hU s
  exact ⟨F.obj.map (homOfLE hVU).op a, (TopCat.Presheaf.germ_res_apply F.obj (homOfLE hVU) x hx a).trans ha⟩

/-- Two local systems have a common basis of opens with constant germs. -/
theorem commonGermBasis {X : TopCat.{0}} [LocallyConnectedSpace X] {F G : RationalSheaves X}
    (hF : HasLocalGermBasis F) (hG : HasLocalGermBasis G) (x : X) (V : Opens X) (hx : x ∈ V) :
    ∃ W : Opens X, x ∈ W ∧ W ≤ V ∧ ∀ y (hy : y ∈ W),
      Function.Bijective ((presh F).germ W y hy).hom ∧ Function.Bijective ((presh G).germ W y hy).hom := by
  obtain ⟨U, hxU, hUV, hU⟩ := hF x V hx
  obtain ⟨L, hxL, hLU, hL⟩ := hG x U hxU
  let W : Opens X := ⟨connectedComponentIn (L : Set X) x, L.isOpen.connectedComponentIn⟩
  have hWL : W ≤ L := connectedComponentIn_subset _ _
  have hWU := hWL.trans hLU
  let : PreconnectedSpace W := (isPreconnected_iff_preconnectedSpace).1 isPreconnected_connectedComponentIn
  refine ⟨W, mem_connectedComponentIn hxL, hWU.trans hUV, fun y hy => ?_⟩
  have f := germ_bijective_on_preconnected_subopen F hF hWU y hy (hU y (hWU hy)).surjective
  have g := germ_bijective_on_preconnected_subopen G hG hWL y hy (hL y (hWL hy)).surjective
  exact ⟨f, g⟩

/-- Two local systems on a locally path-connected base admit a common
trivializing neighbourhood that is path connected. -/
theorem commonPathConnectedGermBasis {X : TopCat.{0}} [LocallyPathConnectedSpace X]
    {F G : RationalSheaves X} (hF : HasLocalGermBasis F) (hG : HasLocalGermBasis G)
    (x : X) (V : Opens X) (hx : x ∈ V) :
    ∃ W : Opens X, x ∈ W ∧ W ≤ V ∧ IsPathConnected (W : Set X) ∧ ∀ y (hy : y ∈ W),
      Function.Bijective ((presh F).germ W y hy).hom ∧
        Function.Bijective ((presh G).germ W y hy).hom := by
  obtain ⟨U, hxU, hUV, hU⟩ := commonGermBasis hF hG x V hx
  let W : Opens X := ⟨pathComponentIn (U : Set X) x, U.isOpen.pathComponentIn x⟩
  have hW : IsPathConnected (W : Set X) := isPathConnected_pathComponentIn hxU
  have hWU : W ≤ U := pathComponentIn_subset
  let : PreconnectedSpace W := (isPreconnected_iff_preconnectedSpace).1 hW.isConnected.isPreconnected
  refine ⟨W, mem_pathComponentIn_self hxU, hWU.trans hUV, hW, fun y hy => ?_⟩
  obtain ⟨hf, hg⟩ := hU y (hWU hy)
  exact ⟨germ_bijective_on_preconnected_subopen F hF hWU y hy hf.surjective,
    germ_bijective_on_preconnected_subopen G hG hWU y hy hg.surjective⟩

/-- On a locally connected space, the actual sheaf kernel of a morphism
of rational local systems again has locally constant germs. -/
theorem kernel_hasLocalGermBasis {X : TopCat.{0}} [LocallyConnectedSpace X] {F G : RationalSheaves X}
    (u : F ⟶ G) (hF : HasLocalGermBasis F) (hG : HasLocalGermBasis G) : HasLocalGermBasis (kernel u) := by
  intro x V hx
  obtain ⟨W, hxW, hWV, hW⟩ := commonGermBasis hF hG x V hx
  refine ⟨W, hxW, hWV, fun y hy => ?_⟩
  obtain ⟨f, g⟩ := hW y hy
  have := germ_kernel_isIso u W y hy ((ConcreteCategory.isIso_iff_bijective _).2 f)
    ((ConcreteCategory.isIso_iff_bijective _).2 g)
  exact ConcreteCategory.bijective_of_isIso _

/-- On a common basis for the source and target, the image germ is
surjective by the quotient map and injective by the inclusion. -/
theorem image_hasLocalGermBasis {X : TopCat.{0}} [LocallyConnectedSpace X] {F G : RationalSheaves X}
    (u : F ⟶ G) (hF : HasLocalGermBasis F) (hG : HasLocalGermBasis G) : HasLocalGermBasis (image u) := by
  classical
  intro x V hx
  obtain ⟨W,hxW,hWV,hW⟩ := commonGermBasis hF hG x V hx
  refine ⟨W,hxW,hWV,fun y hy => ?_⟩
  obtain ⟨hf,hg⟩ := hW y hy
  let P := atOpen W
  let Q := atStalk y
  let t := sectionToStalk W y hy
  let p := factorThruImage u
  let m := image.ι u
  have hm : Function.Injective (P.map m).hom := by
    let : PreservesFiniteLimits P := inferInstanceAs (PreservesFiniteLimits (atOpen W))
    exact (ModuleCat.mono_iff_injective _).mp inferInstance
  have hp : Function.Surjective (Q.map p).hom := by
    let : Q.IsLeftAdjoint := (stalkSkyscraperSheafAdjunction (C := Coeff) y).isLeftAdjoint
    exact (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hNat {A B : RationalSheaves X} (v : A ⟶ B) (a : P.obj A) :
      t.app B (P.map v a) = Q.map v (t.app A a) :=
    ConcreteCategory.congr_hom (t.naturality v) a
  constructor
  · intro a b hEq
    apply hm
    apply hg.injective
    exact (hNat m a).trans ((congrArg (Q.map m).hom hEq).trans (hNat m b).symm)
  · intro a
    obtain ⟨b,hb⟩ := hp a
    obtain ⟨c,hc⟩ := hf.surjective b
    exact ⟨P.map p c, (hNat p c).trans ((congrArg (Q.map p).hom hc).trans hb)⟩

/-- On a connected base it is enough to span the coefficient stalk at
one point. Here the comparison is the stalk map of the actual morphism. -/
theorem stalk_map_surjective_of_one {X : TopCat.{0}} [LocallyConnectedSpace X] [PreconnectedSpace X]
    {F G : RationalSheaves X} (u : F ⟶ G) (hF : HasLocalGermBasis F) (hG : HasLocalGermBasis G)
    (x : X) (hx : Function.Surjective ((atStalk x).map u).hom) :
    ∀ y : X, Function.Surjective ((atStalk y).map u).hom := by
  let T : Set X := {y | Function.Surjective ((atStalk y).map u).hom}
  have hloc (s : X) : ∃ U : Opens X, s ∈ U ∧ ∀ y ∈ U, y ∈ T ↔ s ∈ T := by
    obtain ⟨U, hsU, _, hU⟩ := commonGermBasis hF hG s ⊤ (by trivial)
    have h (y : X) (hy : y ∈ U) : y ∈ T ↔ Function.Surjective (u.hom.app (op U)).hom := by
      change Function.Surjective ((atStalk y).map u).hom ↔ _
      obtain ⟨hf, hg⟩ := hU y hy
      have hm (a : (presh F).obj (op U)) :
          ((atStalk y).map u) ((presh F).germ U y hy a) = (presh G).germ U y hy (u.hom.app (op U) a) :=
        ConcreteCategory.congr_hom ((sectionToStalk U y hy).naturality u).symm a
      constructor
      · intro h' b
        obtain ⟨a, ha⟩ := h' ((presh G).germ U y hy b)
        obtain ⟨c, hc⟩ := hf.surjective a
        exact ⟨c, hg.injective ((hm c).symm.trans (hc ▸ ha))⟩
      · intro h' b
        obtain ⟨c, hc⟩ := hg.surjective b
        obtain ⟨a, ha⟩ := h' c
        exact ⟨(presh F).germ U y hy a, (hm a).trans (ha.symm ▸ hc)⟩
    exact ⟨U, hsU, fun y hy => (h y hy).trans (h s hsU).symm⟩
  have ho : IsOpen T := isOpen_iff_forall_mem_open.mpr fun s hs => by
    obtain ⟨U, hU, h⟩ := hloc s
    exact ⟨U, fun y hy => (h y hy).2 hs, U.isOpen, hU⟩
  have hc : IsClosed T := isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun s hs => by
    obtain ⟨U, hU, h⟩ := hloc s
    exact ⟨U, fun y hy hyT => hs ((h y hy).1 hyT), U.isOpen, hU⟩)
  have hT : T = Set.univ := (show IsClopen T from ⟨hc, ho⟩).eq_univ ⟨x, hx⟩
  intro y
  change y ∈ T
  exact hT ▸ (Set.mem_univ y : y ∈ Set.univ)

/-- A family of sections that spans the target at one point gives an
epimorphism of local systems on the entire connected base. -/
theorem epi_of_stalk_surjective_of_one {X : TopCat.{0}} [LocallyConnectedSpace X] [PreconnectedSpace X]
    {F G : RationalSheaves X} (u : F ⟶ G) (hF : HasLocalGermBasis F) (hG : HasLocalGermBasis G)
    (x : X) (hx : Function.Surjective ((atStalk x).map u).hom) : Epi u := by
  refine ⟨?_⟩
  intro Z f g hfg
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply TopCat.Presheaf.section_ext Z V.unop
  intro y hy
  let T := atStalk y
  let : Epi (T.map u) := (ModuleCat.epi_iff_surjective _).mpr (stalk_map_surjective_of_one u hF hG x hx y)
  have h : T.map f = T.map g := (cancel_epi (T.map u)).mp (by
    rw [← T.map_comp,← T.map_comp,hfg])
  let t := sectionToStalk V.unop y hy
  exact (ConcreteCategory.congr_hom (t.naturality f) a).trans
    ((ConcreteCategory.congr_hom h (t.app G a)).trans (ConcreteCategory.congr_hom (t.naturality g) a).symm)

private theorem germ_product_isIso {X : TopCat.{0}} {ι : Type} [Finite ι] (F : ι → RationalSheaves X)
    (U : Opens X) (x : X) (hx : x ∈ U) (hF : ∀ i, IsIso ((presh (F i)).germ U x hx)) :
    IsIso ((presh (∏ᶜ F)).germ U x hx) := by
  let : Fintype ι := Fintype.ofFinite ι
  let P := atOpen U
  let Q := atStalk x
  let : PreservesFiniteLimits P := inferInstanceAs (PreservesFiniteLimits (atOpen U))
  let : PreservesFiniteLimits (TopCat.Presheaf.stalkFunctor Coeff x) := rationalPresheafStalkFiniteLimits (X := X) x
  let : PreservesFiniteLimits Q := comp_preservesFiniteLimits (forgetS X) (TopCat.Presheaf.stalkFunctor Coeff x)
  let t := sectionToStalk U x hx
  let p := PreservesProduct.iso P F
  let q := PreservesProduct.iso Q F
  let b := Pi.mapIso (fun i => @asIso _ _ _ _ (t.app (F i)) (hF i))
  let e := p ≪≫ b ≪≫ q.symm
  have he : t.app (∏ᶜ F) ≫ q.hom = p.hom ≫ b.hom := by
    apply Pi.hom_ext
    intro i
    have hp : p.hom ≫ Pi.π _ i = P.map (Pi.π F i) := piComparison_comp_π P F i
    have hq : q.hom ≫ Pi.π _ i = Q.map (Pi.π F i) := piComparison_comp_π Q F i
    have hb : b.hom ≫ Pi.π _ i = Pi.π _ i ≫ t.app (F i) := by simp [b]
    rw [Category.assoc, hq, Category.assoc, hb, ← Category.assoc, hp]
    exact (t.naturality (Pi.π F i)).symm
  have hn : t.app (∏ᶜ F) = e.hom := (cancel_mono q.hom).1 (he.trans (by simp [e]))
  change IsIso (t.app (∏ᶜ F))
  rw [hn]
  infer_instance

private theorem hasLocalGermBasis_of_iso {X : TopCat.{0}} {F G : RationalSheaves X} (e : F ≅ G)
    (hG : HasLocalGermBasis G) : HasLocalGermBasis F := by
  intro x V hx
  obtain ⟨U, hxU, hUV, h⟩ := hG x V hx
  refine ⟨U, hxU, hUV, fun y hy => ?_⟩
  let a := sectionToStalk U y hy
  let P := atOpen U
  let Q := atStalk y
  let : IsIso (a.app G) := (ConcreteCategory.isIso_iff_bijective _).2 (h y hy)
  have he : P.map e.hom ≫ a.app G = a.app F ≫ Q.map e.hom := a.naturality e.hom
  let : IsIso (P.map e.hom ≫ a.app G) := inferInstance
  let : IsIso (a.app F ≫ Q.map e.hom) := he ▸ inferInstanceAs (IsIso (P.map e.hom ≫ a.app G))
  let : IsIso (a.app F) := (isIso_comp_right_iff (a.app F) (Q.map e.hom)).1 inferInstance
  exact ConcreteCategory.bijective_of_isIso (a.app F)

/-- Finite direct sums of actual rational local systems are local systems. -/
theorem biproduct_hasLocalGermBasis {X : TopCat.{0}} [LocallyConnectedSpace X] {ι : Type} [Fintype ι]
    (F : ι → RationalSheaves X) (hF : ∀ i, HasLocalGermBasis (F i)) : HasLocalGermBasis (⨁ F) := by
  apply hasLocalGermBasis_of_iso (biproduct.isoProduct F)
  intro x V hx
  have ht (i : ι) := hF i x V hx
  choose U hxU hUV hU using ht
  let L : Opens X := V ⊓ iInf U
  have hxL : x ∈ L := by
    refine ⟨hx, ?_⟩
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr hxU
  let W : Opens X := ⟨connectedComponentIn (L : Set X) x, L.isOpen.connectedComponentIn⟩
  have hWL : W ≤ L := connectedComponentIn_subset _ _
  have hWU (i : ι) : W ≤ U i := hWL.trans (inf_le_right.trans (iInf_le U i))
  let : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  refine ⟨W, mem_connectedComponentIn hxL, hWL.trans inf_le_left, fun y hy => ?_⟩
  have hh (i : ι) := germ_bijective_on_preconnected_subopen (F i) (hF i) (hWU i) y hy (hU i y (hWU i hy)).2
  let : IsIso ((presh (∏ᶜ F)).germ W y hy) := germ_product_isIso F W y hy (fun i => (ConcreteCategory.isIso_iff_bijective _).2 (hh i))
  exact ConcreteCategory.bijective_of_isIso _

#print axioms kernel_hasLocalGermBasis
#print axioms image_hasLocalGermBasis
#print axioms epi_of_stalk_surjective_of_one
#print axioms biproduct_hasLocalGermBasis

end

end Mumford.LocalSystemKernel
