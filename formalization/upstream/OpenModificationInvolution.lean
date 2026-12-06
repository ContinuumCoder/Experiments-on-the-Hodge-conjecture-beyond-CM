import Mumford.CubicSupportedModification

/-! An involution of the base and the local modification glues with its
restriction on the open where the modification is the identity. -/

namespace Mumford.Cubic.Toric.OpenModification

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {X : Scheme.{u}} (M : OpenModification X)

structure Involution where
  base : X ⟶ X
  chart : M.baseOpen ⟶ M.baseOpen
  localModel : M.localModel ⟶ M.localModel
  base_sq : base ≫ base = 𝟙 _
  chart_sq : chart ≫ chart = 𝟙 _
  localModel_sq : localModel ≫ localModel = 𝟙 _
  chart_over : chart ≫ M.baseInclusion = M.baseInclusion ≫ base
  localModel_over : localModel ≫ M.localMap = M.localMap ≫ chart
  outside : ∀ x ∈ M.outside, base x ∈ M.outside

namespace Involution

variable {M} (D : M.Involution)

private theorem liftRange {U : X.Opens} (f : X ⟶ X)
    (h : ∀ x ∈ U, f x ∈ U) : Set.range (U.ι ≫ f) ⊆ Set.range U.ι := by
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨f x.val, h x.val x.property⟩, rfl⟩

private theorem restrictSquare {U : X.Opens} (f : X ⟶ X)
    (h : ∀ x ∈ U, f x ∈ U) (hf : f ≫ f = 𝟙 _) :
    let g := IsOpenImmersion.lift U.ι (U.ι ≫ f) (liftRange f h)
    g ≫ g = 𝟙 _ := by
  intro g
  have hg : g ≫ U.ι = U.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  apply (cancel_mono U.ι).mp
  rw [Category.assoc, hg, ← Category.assoc, hg, Category.assoc, hf, Category.comp_id, Category.id_comp]

private def outsideSign : M.outside.toScheme ⟶ M.outside.toScheme :=
  IsOpenImmersion.lift M.outside.ι (M.outside.ι ≫ D.base) (liftRange D.base D.outside)

private theorem outsideSign_over : D.outsideSign ≫ M.outside.ι = M.outside.ι ≫ D.base :=
  IsOpenImmersion.lift_fac _ _ _

private theorem chart_common (x : M.baseOpen) (hx : x ∈ M.commonOpen) : D.chart x ∈ M.commonOpen := by
  change M.baseInclusion (D.chart x) ∈ M.outside
  exact (congrArg (fun f => f x) D.chart_over).symm ▸ D.outside _ hx

private def commonSign : M.commonOpen.toScheme ⟶ M.commonOpen.toScheme :=
  IsOpenImmersion.lift M.commonOpen.ι (M.commonOpen.ι ≫ D.chart) (liftRange D.chart D.chart_common)

private theorem commonSign_over : D.commonSign ≫ M.commonOpen.ι = M.commonOpen.ι ≫ D.chart :=
  IsOpenImmersion.lift_fac _ _ _

private abbrev V := M.localMap ⁻¹ᵁ M.commonOpen

private theorem local_preimage (x : M.localModel) (hx : x ∈ (V (M := M))) : D.localModel x ∈ (V (M := M)) := by
  change M.localMap (D.localModel x) ∈ M.commonOpen
  exact (congrArg (fun f => f x) D.localModel_over).symm ▸ D.chart_common _ hx

private def liftLocal :
    (V (M := M)).toScheme ⟶ (V (M := M)).toScheme :=
  IsOpenImmersion.lift (V (M := M)).ι ((V (M := M)).ι ≫ D.localModel)
    (liftRange D.localModel D.local_preimage)

private theorem liftLocal_over : D.liftLocal ≫ (V (M := M)).ι =
    (V (M := M)).ι ≫ D.localModel := IsOpenImmersion.lift_fac _ _ _

private theorem commonToLocal_comm :
    M.commonToLocal ≫ D.localModel = D.commonSign ≫ M.commonToLocal := by
  let g := M.localMap ∣_ M.commonOpen
  have hg : g ≫ M.commonOpen.ι = (V (M := M)).ι ≫ M.localMap := morphismRestrict_ι _ _
  have hc : D.liftLocal ≫ g = g ≫ D.commonSign := by
    apply (cancel_mono M.commonOpen.ι).mp
    rw [Category.assoc, hg, ← Category.assoc, D.liftLocal_over, Category.assoc,
      D.localModel_over, ← Category.assoc, ← hg, Category.assoc,
      Category.assoc g D.commonSign, D.commonSign_over]
  have hd : inv g ≫ D.liftLocal = D.commonSign ≫ inv g := by
    apply (cancel_mono g).mp
    rw [Category.assoc, hc, IsIso.inv_hom_id_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  change (inv g ≫ (V (M := M)).ι) ≫ D.localModel = D.commonSign ≫ inv g ≫ (V (M := M)).ι
  rw [Category.assoc, ← D.liftLocal_over, ← Category.assoc, hd, Category.assoc]

private theorem commonToOutside_comm :
    M.commonToOutside ≫ D.outsideSign = D.commonSign ≫ M.commonToOutside := by
  apply (cancel_mono M.outside.ι).mp
  rw [Category.assoc, D.outsideSign_over, ← Category.assoc, M.commonToOutside_over,
    Category.assoc, ← D.chart_over, ← Category.assoc, ← D.commonSign_over,
    Category.assoc, ← M.commonToOutside_over, Category.assoc]

private def onModel (b : Bool) : M.model b ⟶ M.model b := by
  cases b
  · exact D.localModel
  · exact D.outsideSign

private theorem onModel_sq (b : Bool) : D.onModel b ≫ D.onModel b = 𝟙 _ := by
  cases b
  · exact D.localModel_sq
  · exact restrictSquare D.base D.outside D.base_sq

private theorem onModel_over (b : Bool) : D.onModel b ≫ M.modelToBase b = M.modelToBase b ≫ D.base := by
  cases b
  · change D.localModel ≫ M.localMap ≫ M.baseInclusion = (M.localMap ≫ M.baseInclusion) ≫ D.base
    rw [← Category.assoc, D.localModel_over, Category.assoc, D.chart_over, Category.assoc]
  · exact D.outsideSign_over

private theorem onModel_common (b : Bool) :
    M.commonToModel b ≫ D.onModel b = D.commonSign ≫ M.commonToModel b := by
  cases b
  · exact D.commonToLocal_comm
  · exact D.commonToOutside_comm

private def cocone : Cocone M.diagram :=
  WidePushoutShape.mkCocone (D.commonSign ≫ colimit.ι M.diagram none)
    (fun b => D.onModel b ≫ M.modelInclusion b) (fun b => by
      change M.commonToModel b ≫ D.onModel b ≫ M.modelInclusion b = _
      rw [← Category.assoc, D.onModel_common, Category.assoc, M.commonToModel_comp])

/-- The endomorphism of the actual glued modification. -/
def global : M.globalModel ⟶ M.globalModel := colimit.desc M.diagram D.cocone

private theorem global_chart (b : Bool) :
    M.modelInclusion b ≫ D.global = D.onModel b ≫ M.modelInclusion b :=
  colimit.ι_desc D.cocone (some b)

private theorem hom_ext_models {W : Scheme.{u}} {f g : M.globalModel ⟶ W}
    (h : ∀ b, M.modelInclusion b ≫ f = M.modelInclusion b ≫ g) : f = g := by
  apply colimit.hom_ext
  intro j
  cases j with
  | none => rw [← M.commonToModel_comp false, Category.assoc, h, Category.assoc]
  | some b => exact h b

theorem global_sq : D.global ≫ D.global = 𝟙 _ := by
  apply hom_ext_models
  intro b
  rw [← Category.assoc, D.global_chart, Category.assoc, D.global_chart, ← Category.assoc,
    D.onModel_sq, Category.id_comp, Category.comp_id]

theorem global_over : D.global ≫ M.toBase = M.toBase ≫ D.base := by
  apply hom_ext_models
  intro b
  rw [← Category.assoc, D.global_chart, Category.assoc, M.modelInclusion_toBase, D.onModel_over,
    ← Category.assoc, M.modelInclusion_toBase]

#print axioms global_sq
#print axioms global_over

end Involution

end

end Mumford.Cubic.Toric.OpenModification
