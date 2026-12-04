import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Trivialization of a rational local system

A rational sheaf whose germs are locally exhibited by one section space
defines an étalé covering. On a simply connected space, uniqueness and
existence of lifts identify global sections with any stalk. The resulting
constant sheaf comparison uses the ordinary sheafification map.
-/

namespace Mumford.SimplyConnectedLocalSheaf

open CategoryTheory Limits Opposite TopologicalSpace Filter TopCat.Presheaf
open scoped Topology

noncomputable section

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Sheaves (X : TopCat.{0}) := TopCat.Sheaf Coeff X

variable {X : TopCat.{0}} (F : Sheaves X)

private abbrev underlying : X.Presheaf Coeff := F.1

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local instance : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

/-- The local triviality condition for a sheaf in terms of its actual
section-to-stalk maps. -/
def HasLocalGermCharts : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∀ y (hy : y ∈ U), Function.Bijective ((underlying F).germ U y hy).hom

/-- The same charts form a neighborhood basis at every point. -/
def HasLocalGermBasis : Prop :=
  ∀ (x : X) (V : Opens X), x ∈ V → ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧
    ∀ y (hy : y ∈ U), Function.Bijective ((underlying F).germ U y hy).hom

/-- A basis supplies a chart at every point. -/
theorem HasLocalGermBasis.hasLocalGermCharts (hF : HasLocalGermBasis F) : HasLocalGermCharts F := by
  intro x
  obtain ⟨U, hx, _, hU⟩ := hF x ⊤ (by trivial)
  exact ⟨U, hx, hU⟩

private def germPair (U : Opens X) (y : X) (hy : y ∈ U) (s : F.1.obj (op U)) : (underlying F).EtaleSpace :=
  ⟨y, (underlying F).germ U y hy s⟩

private theorem lift_is_locally_germ (L : C(X, (underlying F).EtaleSpace))
    (hL : ∀ y, (L y).base = y) (x : X) :
    ∃ (U : Opens X), x ∈ U ∧
      ∃ s : F.1.obj (op U), ∀ y (hy : y ∈ U), L y = germPair F U y hy s := by
  obtain ⟨V, _, v, hv⟩ := TopCat.Presheaf.EtaleSpace.exists_section_of_tendsto
    (L.continuous.continuousAt (x := x))
  have hm : {y : X | ∃ hy : (L y).base ∈ V, (L y).germ = (underlying F).germ V (L y).base hy v} ∈ 𝓝 x := hv
  obtain ⟨T, hT, hTo, hxT⟩ := mem_nhds_iff.mp hm
  let U : Opens X := ⟨T, hTo⟩
  have hUV : U ≤ V := fun y hy => hL y ▸ (hT hy).choose
  let r : U ⟶ V := homOfLE hUV
  refine ⟨U, hxT, F.1.map r.op v, fun y hy => ?_⟩
  have he : L y = germPair F V y (hUV hy) v := by
    obtain ⟨hyV, hg⟩ := hT hy
    have ofGerm (g : (underlying F).EtaleSpace) (hzy : g.base = y)
        (hz : g.base ∈ V) (ha : g.germ = (underlying F).germ V g.base hz v) :
        g = germPair F V y (hUV hy) v := by
      obtain ⟨z, a⟩ := g
      change z = y at hzy
      subst z
      exact congrArg (fun g => TopCat.Presheaf.EtaleSpace.mk y g) ha
    exact ofGerm (L y) (hL y) hyV hg
  exact he.trans (congrArg (fun g => TopCat.Presheaf.EtaleSpace.mk y g)
    (TopCat.Presheaf.germ_res_apply F.1 r y hy v).symm)

private theorem lift_is_global_germ (L : C(X, (underlying F).EtaleSpace))
    (hL : ∀ y, (L y).base = y) :
    ∃ s : F.1.obj (op ⊤), ∀ y, L y = germPair F ⊤ y (by trivial) s := by
  choose U hxU s hs using lift_is_locally_germ F L hL
  let r (x : X) : U x ⟶ ⊤ := homOfLE le_top
  have hcover : (⊤ : Opens X) ≤ iSup U := fun x _ => Opens.mem_iSup.mpr ⟨x, hxU x⟩
  have hcompat : TopCat.Presheaf.IsCompatible F.1 U s := by
    intro x y
    apply TopCat.Presheaf.section_ext F
    intro z hz
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    have h := (hs x z hz.1).symm.trans (hs y z hz.2)
    simpa only [germPair, TopCat.Presheaf.EtaleSpace.mk.injEq, heq_eq_eq, true_and] using h
  obtain ⟨v, hv, _⟩ := F.existsUnique_gluing' U ⊤ r hcover s hcompat
  refine ⟨v, fun x => (hs x x (hxU x)).trans ?_⟩
  apply congrArg (fun g => TopCat.Presheaf.EtaleSpace.mk x g)
  rw [← hv x, TopCat.Presheaf.germ_res_apply]

/-- On a preconnected base, a single germ determines any global section
of a locally trivial rational sheaf. -/
theorem globalGerm_injective [PreconnectedSpace X] (hF : HasLocalGermCharts F) (x : X) :
    Function.Injective ((underlying F).germ ⊤ x (by trivial)).hom := by
  intro s t heq
  let W : Set X := {y | (underlying F).germ ⊤ y (by trivial) s = (underlying F).germ ⊤ y (by trivial) t}
  have hloc (y : X) : ∃ U : Opens X, y ∈ U ∧ ∀ z ∈ U, z ∈ W ↔ y ∈ W := by
    obtain ⟨U, hy, hu⟩ := hF y
    let r : U ⟶ ⊤ := homOfLE le_top
    have e (z : X) (hz : z ∈ U) : z ∈ W ↔ F.1.map r.op s = F.1.map r.op t := by
      change (underlying F).germ ⊤ z (by trivial) s = (underlying F).germ ⊤ z (by trivial) t ↔ _
      rw [← TopCat.Presheaf.germ_res_apply F.1 r z hz s,
        ← TopCat.Presheaf.germ_res_apply F.1 r z hz t]
      exact (hu z hz).injective.eq_iff
    exact ⟨U, hy, fun z hz => (e z hz).trans (e y hy).symm⟩
  have ho : IsOpen W := isOpen_iff_forall_mem_open.mpr fun y hy => by
    obtain ⟨U, hU, h⟩ := hloc y
    exact ⟨U, fun z hz => (h z hz).2 hy, U.isOpen, hU⟩
  have hc : IsClosed W := isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun y hy => by
    obtain ⟨U, hU, h⟩ := hloc y
    exact ⟨U, fun z hz hzW => hy ((h z hz).1 hzW), U.isOpen, hU⟩)
  have hfull : W = Set.univ := (show IsClopen W from ⟨hc, ho⟩).eq_univ ⟨x, heq⟩
  apply TopCat.Presheaf.section_ext F ⊤ s t
  intro y _
  have hy : y ∈ W := hfull ▸ Set.mem_univ y
  exact hy

/-- Every stalk of a locally trivial rational sheaf on a simply connected,
locally path connected space is the actual global section space. -/
theorem globalGerm_bijective [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hF : HasLocalGermCharts F) (x : X) :
    Function.Bijective ((underlying F).germ ⊤ x (by trivial)).hom := by
  refine ⟨globalGerm_injective F hF x, fun a => ?_⟩
  have hc : IsCoveringMap (TopCat.Presheaf.EtaleSpace.base (F := F.1)) :=
    TopCat.Presheaf.EtaleSpace.isCoveringMap_base (F := underlying F) hF
  obtain ⟨L, ⟨hx, hL⟩, _⟩ := hc.existsUnique_continuousMap_lifts
    (.id X) x (TopCat.Presheaf.EtaleSpace.mk x a) rfl
  obtain ⟨s, hs⟩ := lift_is_global_germ F L (fun y => congrFun hL y)
  refine ⟨s, ?_⟩
  have h := (hs x).symm.trans hx
  simpa only [germPair, TopCat.Presheaf.EtaleSpace.mk.injEq, heq_eq_eq, true_and] using h

private def constantRestriction :
    (Functor.const (Opens X)ᵒᵖ).obj (F.1.obj (op ⊤)) ⟶ F.1 where
  app U := F.1.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
  naturality U V i := by
    change (𝟙 (F.1.obj (op ⊤))) ≫ F.1.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op =
      F.1.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op ≫ F.1.map i
    simp only [Category.id_comp, ← Functor.map_comp]
    exact congrArg F.1.map (Subsingleton.elim _ _)

/-- The global sections, viewed as constant coefficients, recover the
original rational sheaf by actual sheafification. -/
def constantIso [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hF : HasLocalGermCharts F) :
    (constantSheaf (Opens.grothendieckTopology X) Coeff).obj (F.1.obj (op ⊤)) ≅ F := by
  let u := constantRestriction F
  have hi : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) u := by
    constructor
    intro U a b hab x hx
    refine ⟨U.unop, 𝟙 _, ?_, hx⟩
    have he := congrArg ((underlying F).germ U.unop x hx).hom hab
    change (underlying F).germ U.unop x hx (F.1.map (homOfLE le_top).op a) =
      (underlying F).germ U.unop x hx (F.1.map (homOfLE le_top).op b) at he
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at he
    exact (globalGerm_bijective F hF x).injective he
  have hs : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) u := by
    apply (TopCat.Presheaf.isLocallySurjective_iff u).2
    intro U s x hx
    obtain ⟨a, ha⟩ := (globalGerm_bijective F hF x).surjective ((underlying F).germ U x hx s)
    obtain ⟨V, hxV, r, t, he⟩ := (underlying F).germ_eq
      (U := ⊤) (V := U) x (by trivial) hx a s ha
    refine ⟨V, t.le, ⟨a, ?_⟩, hxV⟩
    exact he
  let J := Opens.grothendieckTopology X
  have hu : IsIso ((presheafToSheaf J Coeff).map u) :=
    (J.W_iff u).mp (J.W_of_isLocallyBijective u)
  exact asIso ((presheafToSheaf J Coeff).map u) ≪≫ (sheafificationIso F).symm

#print axioms globalGerm_bijective
#print axioms constantIso

end

end Mumford.SimplyConnectedLocalSheaf
