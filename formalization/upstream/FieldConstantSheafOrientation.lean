import MumfordUpstream.RationalOrientationSheaf

/-! A global section of a sheaf of vector spaces specifies a map from
the constant sheaf and determines its normalization on all stalks. -/

namespace MumfordUpstream.FieldConstantSheafOrientation

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable (K : Type) [Field K]

private abbrev C := ModuleCat.{0} K
private abbrev Q := ModuleCat.of K K
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev constP (X : TopCat.{0}) : TopCat.Presheaf (C K) X :=
  (Functor.const (Opens X)ᵒᵖ).obj (Q K)

local instance fieldHasSheafify (X : TopCat.{0}) : HasSheafify (J X) (C K) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (C K)) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

abbrev fieldConstantSheaf (X : TopCat.{0}) : X.Sheaf (C K) :=
  (constantSheaf (J X) (C K)).obj (Q K)

private abbrev stalk (X : TopCat.{0}) (x : X) :=
  TopCat.Sheaf.forget (C K) X ⋙ TopCat.Presheaf.stalkFunctor (C K) x
private abbrev unit (X : TopCat.{0}) := toSheafify (J X) (constP K X)
private abbrev topAdj (X : TopCat.{0}) :=
  constantSheafAdj (J X) (C K) (isTerminalTop : IsTerminal (⊤ : Opens X))

private def topLinearHom {X : TopCat.{0}} (F : X.Sheaf (C K)) (s : F.presheaf.obj (op ⊤)) :
    Q K ⟶ F.presheaf.obj (op ⊤) := ModuleCat.ofHom ((LinearMap.toSpanSingleton K _) s)

def sectionConstantMap {X : TopCat.{0}} (F : X.Sheaf (C K)) (s : F.presheaf.obj (op ⊤)) :
    fieldConstantSheaf K X ⟶ F :=
  ((topAdj K X).homEquiv (Q K) F).symm (topLinearHom K F s)

theorem sectionConstantMap_unit {X : TopCat.{0}} (F : X.Sheaf (C K)) (s : F.presheaf.obj (op ⊤)) :
    (unit K X ≫ (sectionConstantMap K F s).hom).app (op ⊤) = topLinearHom K F s := by
  have h := Equiv.apply_symm_apply ((topAdj K X).homEquiv (Q K) F) (topLinearHom K F s)
  rw [Adjunction.homEquiv_unit] at h
  exact h

private theorem constantPresheaf_germ_isIso {X : TopCat.{0}} (x : X) (U : Opens X) (h : x ∈ U) :
    IsIso ((constP K X).germ U x h) := by
  let V := (OpenNhds.inclusion x).op ⋙ constP K X
  let W := (OpenNhds x)ᵒᵖ
  have : IsConnected W := by dsimp [W]; infer_instance
  let coc : Cocone V := constCocone W (Q K)
  let e := (colimit.isColimit V).coconePointUniqueUpToIso (isColimitConstCocone W (Q K))
  let term : W := op ⟨U,h⟩
  have he : (constP K X).germ U x h ≫ e.hom = 𝟙 (Q K) := (colimit.isColimit V).fac coc term
  let : IsIso ((constP K X).germ U x h ≫ e.hom) := he ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ e.hom

def constantStalkIso {X : TopCat.{0}} (x : X) :
    Q K ≅ (stalk K X x).obj (fieldConstantSheaf K X) := by
  let S := TopCat.Presheaf.stalkFunctor (C K) x
  let e := S.map (unit K X)
  let a := (constP K X).germ ⊤ x (by trivial)
  let he : IsIso e := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := X) x (C K) (constP K X)
  let ha : IsIso a := constantPresheaf_germ_isIso K x ⊤ (by trivial)
  exact (@asIso _ _ _ _ a ha) ≪≫ (@asIso _ _ _ _ e he)

theorem constantStalkIso_one {X : TopCat.{0}} (x : X) :
    (constantStalkIso K x).hom 1 = (fieldConstantSheaf K X).presheaf.germ ⊤ x (by trivial)
      ((unit K X).app (op ⊤) (1 : K)) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x (by trivial) (unit K X) (1 : K)

theorem sectionConstantMap_stalk_one {X : TopCat.{0}} (F : X.Sheaf (C K))
    (s : F.presheaf.obj (op ⊤)) (x : X) :
    (stalk K X x).map (sectionConstantMap K F s) ((constantStalkIso K x).hom 1) =
      F.presheaf.germ ⊤ x (by trivial) s := by
  rw [constantStalkIso_one]
  let f := (sectionConstantMap K F s).hom
  have h := TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x (by trivial) f ((unit K X).app (op ⊤) (1 : K))
  have hu : f.app (op ⊤) ((unit K X).app (op ⊤) (1 : K)) = s := by
    change (unit K X ≫ f).app (op ⊤) (1 : K) = s
    have he : (unit K X ≫ f).app (op ⊤) (1 : K) = topLinearHom K F s (1 : K) :=
      ConcreteCategory.congr_hom (sectionConstantMap_unit K F s) (1 : K)
    exact he.trans (one_smul K s)
  exact h.trans (congrArg (fun a => F.presheaf.germ ⊤ x (by trivial) a) hu)

private theorem scalar_isIso (a : Q K ⟶ Q K) (ha : a 1 ≠ 0) : IsIso a := by
  apply (ConcreteCategory.isIso_iff_bijective a).2
  have h (b : K) : a b = b * a 1 := by
    change a.hom b = b * a.hom 1
    conv_lhs => rw [← mul_one b]
    exact a.hom.map_smul b 1
  exact ⟨fun _ _ e => mul_right_cancel₀ ha ((h _).symm.trans (e.trans (h _))),
    fun b => ⟨b / a 1, (h _).trans (div_mul_cancel₀ _ ha)⟩⟩

theorem sectionConstantMap_stalk_isIso {X : TopCat.{0}} (F : X.Sheaf (C K))
    (s : F.presheaf.obj (op ⊤)) (x : X) (e : (stalk K X x).obj F ≅ Q K)
    (hs : F.presheaf.germ ⊤ x (by trivial) s ≠ 0) :
    IsIso ((stalk K X x).map (sectionConstantMap K F s)) := by
  let a := (constantStalkIso K x).hom
  let f := (stalk K X x).map (sectionConstantMap K F s)
  let b := e.hom
  have h : (a ≫ f ≫ b) 1 ≠ 0 := by
    intro h₀
    apply hs
    apply e.toLinearEquiv.injective
    change b (F.presheaf.germ ⊤ x (by trivial) s) = b 0
    rw [← sectionConstantMap_stalk_one K F s x, b.hom.map_zero]
    exact h₀
  let : IsIso ((a ≫ f) ≫ b) := by rw [Category.assoc]; exact scalar_isIso K _ h
  have : IsIso (a ≫ f) := IsIso.of_isIso_comp_right _ b
  exact IsIso.of_isIso_comp_left a f

private theorem scalar_hom_ext {M : C K} {f g : Q K ⟶ M} (h : f 1 = g 1) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change f.hom r = g.hom r
  rw [← mul_one r]
  exact (f.hom.map_smul r 1).trans ((congrArg (r • ·) h).trans (g.hom.map_smul r 1).symm)

def fieldConstantRestriction {Y X : TopCat.{0}} (j : Y ⟶ X) :
    fieldConstantSheaf K X ⟶ (TopCat.Sheaf.pushforward (C K) j).obj (fieldConstantSheaf K Y) :=
  ((sheafificationAdjunction (J X) (C K)).homEquiv (constP K X) _).symm
    (Functor.whiskerLeft (Opens.map j).op (unit K Y))

theorem fieldConstantRestriction_unit {Y X : TopCat.{0}} (j : Y ⟶ X) :
    unit K X ≫ (fieldConstantRestriction K j).hom =
      Functor.whiskerLeft (Opens.map j).op (unit K Y) := by
  let F := (TopCat.Sheaf.pushforward (C K) j).obj (fieldConstantSheaf K Y)
  let e := (sheafificationAdjunction (J X) (C K)).homEquiv (constP K X) F
  have h := Equiv.apply_symm_apply e (Functor.whiskerLeft (Opens.map j).op (unit K Y))
  change (sheafificationAdjunction (J X) (C K)).homEquiv (constP K X) F (fieldConstantRestriction K j) =
    Functor.whiskerLeft (Opens.map j).op (unit K Y) at h
  rw [Adjunction.homEquiv_unit] at h
  exact h

theorem fieldConstantRestriction_stalk_isIso {Y X : TopCat.{0}} (j : Y ⟶ X)
    (hj : Topology.IsInducing j) (y : Y) :
    IsIso ((stalk K X (j y)).map (fieldConstantRestriction K j)) := by
  let A := fieldConstantSheaf K Y
  let f := fieldConstantRestriction K j
  let p := A.presheaf.stalkPushforward (C K) j y
  let : IsIso p := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing (C K) hj A.presheaf y
  let S := stalk K X (j y)
  let e := (constantStalkIso K (j y)).hom
  have h : e ≫ S.map f ≫ p = (constantStalkIso K y).hom := by
    apply scalar_hom_ext K
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, constantStalkIso_one K (j y)]
    refine Eq.trans ?_ (constantStalkIso_one K (X := Y) y).symm
    have hh := TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ (j y) (by trivial) f.hom
      ((unit K X).app (op ⊤) (1 : K))
    change (TopCat.Presheaf.stalkFunctor (C K) (j y)).map f.hom _ = _ at hh
    change p ((TopCat.Presheaf.stalkFunctor (C K) (j y)).map f.hom _) = _
    rw [hh]
    have hu := congrArg (fun k => k.app (op (⊤ : Opens X))) (fieldConstantRestriction_unit K j)
    have hw := ConcreteCategory.congr_hom hu (1 : K)
    change f.hom.app (op ⊤) ((unit K X).app (op ⊤) (1 : K)) = (unit K Y).app (op ⊤) (1 : K) at hw
    rw [hw]
    exact ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ
      (C K) j A.presheaf ⊤ y (by trivial)) ((unit K Y).app (op ⊤) (1 : K))
  let : IsIso (e ≫ S.map f ≫ p) := h ▸ inferInstance
  have : IsIso (S.map f ≫ p) := IsIso.of_isIso_comp_left e _
  exact IsIso.of_isIso_comp_right _ p

#print axioms sectionConstantMap_stalk_isIso
#print axioms fieldConstantRestriction_stalk_isIso

end
end MumfordUpstream.FieldConstantSheafOrientation
