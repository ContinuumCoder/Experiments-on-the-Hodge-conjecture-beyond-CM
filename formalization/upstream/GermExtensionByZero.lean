import OAI.AlgebraicGeometry.Comparison.Betti.Godement.Locality
import MumfordUpstream.ClosedPushforwardStalk

/-! Extension by zero inside an ambient sheaf, expressed by vanishing
of germs on the closed complement. This presentation uses the actual
Godement stalk-family sheaf. -/

namespace Mumford.GermExtensionByZero

open OAI CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open CategoryTheory.Preadditive
open OAI.AlgebraicGeometry.Comparison.Betti.Godement
open OAI.AlgebraicGeometry.Comparison.Betti.Godement.Functor (stalkFamilyFunctor stalkFamilyUnit)
open TopCat.Presheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : TopCat.{0}} (E : Set X)

abbrev Sheaves := X.Sheaf (ModuleCat ℂ)

open Classical in
private def boundaryProjectionApp (F : Sheaves (X := X)) :
    (stalkFamilyFunctor X).obj F ⟶ (stalkFamilyFunctor X).obj F where
  hom :=
    { app U := ModuleCat.ofHom {
        toFun := fun a x => if x.val ∈ E then a x else 0
        map_add' := by
          classical
          intro a b
          funext x
          by_cases hx : x.val ∈ E <;> simp [hx]
        map_smul' := by
          classical
          intro c a
          funext x
          by_cases hx : x.val ∈ E <;> simp [hx] }
      naturality := by intro V W j; rfl }

def boundaryProjection : stalkFamilyFunctor X ⟶ stalkFamilyFunctor X where
  app := boundaryProjectionApp E
  naturality := by
    classical
    intro F G a
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    funext x
    change (if x.val ∈ E then (stalkFunctor (ModuleCat ℂ) x.val).map a.hom (s x) else 0) =
      (stalkFunctor (ModuleCat ℂ) x.val).map a.hom (if x.val ∈ E then s x else 0)
    by_cases hx : x.val ∈ E
    · simp [hx]
    · rw [ite_eq_right hx, ite_eq_right hx]
      exact ((stalkFunctor (ModuleCat ℂ) x.val).map a.hom).hom.map_zero.symm

def boundaryGerms : 𝟭 (Sheaves (X := X)) ⟶ stalkFamilyFunctor X :=
  stalkFamilyUnit X ≫ boundaryProjection E

open Classical in
@[simp] theorem boundaryGerms_app (F : Sheaves (X := X)) (U : Opens X)
    (a : F.obj.obj (op U)) (x : U) :
    ((boundaryGerms E).app F).hom.app (op U) a x =
      if x.val ∈ E then germ F.obj U x.val x.property a else 0 := rfl

/-- The subsheaf of sections whose germs vanish on the closed complement. -/
def extensionFunctor : Sheaves (X := X) ⥤ Sheaves (X := X) where
  obj F := kernel ((boundaryGerms E).app F)
  map f := kernel.map _ _ f ((stalkFamilyFunctor X).map f) ((boundaryGerms E).naturality f).symm
  map_id _ := by
    apply (cancel_mono (kernel.ι ((boundaryGerms E).app _))).mp
    simp
  map_comp _ _ := by
    apply (cancel_mono (kernel.ι ((boundaryGerms E).app _))).mp
    simp [Category.assoc]

def extensionInclusion : extensionFunctor E ⟶ 𝟭 (Sheaves (X := X)) where
  app F := kernel.ι ((boundaryGerms E).app F)
  naturality := by simp [extensionFunctor]

instance extensionFunctor_additive : (extensionFunctor E).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι ((boundaryGerms E).app _))).mp
    simp [extensionFunctor, add_comp, comp_add]

private def evaluationStalk (F : Sheaves (X := X)) (x : X) :
    stalk ((stalkFamilyFunctor X).obj F).obj x ⟶ stalk F.obj x :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ ((stalkFamilyFunctor X).obj F).obj) {
    pt := stalk F.obj x
    ι :=
      { app := fun U => ModuleCat.ofHom (LinearMap.proj (⟨x,U.unop.property⟩ : U.unop.val))
        naturality := by intro U V i; rfl } }

private theorem germ_evaluationStalk (F : Sheaves (X := X)) (x : X)
    (U : Opens X) (hx : x ∈ U) :
    germ ((stalkFamilyFunctor X).obj F).obj U x hx ≫ evaluationStalk F x =
      ModuleCat.ofHom (LinearMap.proj (⟨x,hx⟩ : U)) :=
  colimit.ι_desc _ (op (⟨U,hx⟩ : OpenNhds x))

theorem stalk_boundaryGerms_comp_evaluation (F : Sheaves (X := X)) (x : X) (hx : x ∈ E) :
    (stalkFunctor (ModuleCat ℂ) x).map ((boundaryGerms E).app F).hom ≫
      evaluationStalk F x = 𝟙 _ := by
  apply stalk_hom_ext
  intro U hU
  rw [stalkFunctor_map_germ_assoc, germ_evaluationStalk]
  change _ = germ F.obj U x hU ≫ 𝟙 _
  rw [Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change ((boundaryGerms E).app F).hom.app (op U) a ⟨x,hU⟩ = _
  rw [boundaryGerms_app, ite_eq_left hx]
  rfl

theorem stalk_boundaryGerms_eq_zero (F : Sheaves (X := X)) (hE : IsClosed E)
    (x : X) (hx : x ∉ E) :
    (stalkFunctor (ModuleCat ℂ) x).map ((boundaryGerms E).app F).hom = 0 := by
  apply Locality.stalkMap_zero_of_vanishesOn _ ⟨Eᶜ,hE.isOpen_compl⟩ _ x hx
  intro U hU
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  funext y
  rw [boundaryGerms_app, ite_eq_right (hU y.property)]
  rfl

private abbrev sheafStalk (x : X) :=
  TopCat.Sheaf.forget (ModuleCat ℂ) X ⋙ stalkFunctor (ModuleCat ℂ) x

theorem isZero_extension_stalk_on_closed (F : Sheaves (X := X)) (x : X) (hx : x ∈ E) :
    IsZero ((sheafStalk x).obj ((extensionFunctor E).obj F)) := by
  let T := sheafStalk x
  let u := (boundaryGerms E).app F
  have hret : T.map u ≫ evaluationStalk F x = 𝟙 _ :=
    stalk_boundaryGerms_comp_evaluation E F x hx
  have : Mono (T.map u) := by
    constructor
    intro W a b hab
    simpa only [Category.assoc, hret, Category.comp_id] using
      congrArg (· ≫ evaluationStalk F x) hab
  exact (isZero_kernel_of_mono (T.map u)).of_iso (PreservesKernel.iso T u)

theorem extension_stalk_isIso_off_closed (F : Sheaves (X := X)) (hE : IsClosed E)
    (x : X) (hx : x ∉ E) :
    IsIso ((sheafStalk x).map ((extensionInclusion E).app F)) := by
  let T := sheafStalk x
  let u := (boundaryGerms E).app F
  have hzero : T.map u = 0 := stalk_boundaryGerms_eq_zero E F hE x hx
  have : IsIso (kernel.ι (T.map u)) := by
    let e := kernelIsoOfEq hzero
    have he : e.hom ≫ kernel.ι (0 : T.obj F ⟶ T.obj ((stalkFamilyFunctor X).obj F)) =
        kernel.ι (T.map u) := by simp [e]
    rw [← he]
    infer_instance
  change IsIso (T.map (kernel.ι u))
  rw [← kernelComparison_comp_ι]
  infer_instance

/-- The actual extension-by-zero functor is exact for a closed complement. -/
theorem extension_map_exact (hE : IsClosed E) (S : ShortComplex (Sheaves (X := X)))
    (hS : S.Exact) : (S.map (extensionFunctor E)).Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).2
  intro x
  let T := sheafStalk x
  by_cases hx : x ∈ E
  · apply ShortComplex.exact_of_isZero_X₂
    exact isZero_extension_stalk_on_closed E S.X₂ x hx
  · have (F : Sheaves (X := X)) : IsIso (T.map ((extensionInclusion E).app F)) :=
      extension_stalk_isIso_off_closed E F hE x hx
    let A := (S.map (extensionFunctor E)).map T
    let B := S.map T
    have e : A ≅ B := ShortComplex.isoMk
      (asIso (T.map ((extensionInclusion E).app S.X₁)))
      (asIso (T.map ((extensionInclusion E).app S.X₂)))
      (asIso (T.map ((extensionInclusion E).app S.X₃)))
      (by
        change T.map ((extensionInclusion E).app S.X₁) ≫ T.map S.f =
          T.map ((extensionFunctor E).map S.f) ≫ T.map ((extensionInclusion E).app S.X₂)
        have h := congrArg T.map ((extensionInclusion E).naturality S.f).symm
        simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.id_map] using h)
      (by
        change T.map ((extensionInclusion E).app S.X₂) ≫ T.map S.g =
          T.map ((extensionFunctor E).map S.g) ≫ T.map ((extensionInclusion E).app S.X₃)
        have h := congrArg T.map ((extensionInclusion E).naturality S.g).symm
        simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.id_map] using h)
    exact ShortComplex.exact_of_iso e.symm
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).1 hS x)

/-- The actual ambient section represented by an extension-by-zero section
vanishes on an open neighborhood of the closed part of its domain. -/
theorem exists_open_restriction_eq_zero (F : Sheaves (X := X)) (U : Opens X)
    (a : ((extensionFunctor E).obj F).obj.obj (op U)) :
    ∃ (V : Opens X) (hle : V ≤ U), E ∩ (U : Set X) ⊆ V ∧
      F.obj.map (homOfLE hle).op (((extensionInclusion E).app F).hom.app (op U) a) = 0 := by
  classical
  let b := ((extensionInclusion E).app F).hom.app (op U) a
  have hz : ((boundaryGerms E).app F).hom.app (op U) b = 0 := by
    exact ConcreteCategory.congr_hom
      (congrArg (fun q => q.hom.app (op U)) (kernel.condition ((boundaryGerms E).app F))) a
  have hAt (x : X) (hx : x ∈ E ∩ (U : Set X)) : germ F.obj U x hx.2 b = 0 := by
    have h := congrFun hz ⟨x,hx.2⟩
    rwa [boundaryGerms_app, ite_eq_left hx.1] at h
  have hLift (x : ↥(E ∩ (U : Set X))) :
      ∃ (W : Opens X) (_ : x.val ∈ W) (j : W ⟶ U), F.obj.map j.op b = 0 :=
    (OAI.AlgebraicTopology.Cohomology.Singular.StalkExactnessAt.germ_eq_zero_iff_locally_zero
      F.obj x.val U x.property.2 b).1 (hAt x.val x.property)
  choose W hxW j hj using hLift
  let V := ⨆ x, W x
  have hle : V ≤ U := iSup_le fun x => (j x).le
  refine ⟨V,hle,?_,?_⟩
  · exact fun x hx => le_iSup W ⟨x,hx⟩ (hxW ⟨x,hx⟩)
  · apply section_ext F V
    intro y hy
    obtain ⟨x,hyW⟩ := Opens.mem_iSup.mp hy
    have hg := germ_res_apply F.obj (j x) y hyW b
    rw [hj x, map_zero] at hg
    rw [germ_res_apply, ← hg, map_zero]

#print axioms stalk_boundaryGerms_comp_evaluation
#print axioms stalk_boundaryGerms_eq_zero
#print axioms extension_map_exact
#print axioms exists_open_restriction_eq_zero

end
end Mumford.GermExtensionByZero
