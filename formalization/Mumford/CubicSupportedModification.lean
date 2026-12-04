import OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement

/-! A modification of one open glues to the identity on the
complementary open when its restriction over the overlap is an
isomorphism. The two native chart squares are pullbacks. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section
set_option maxHeartbeats 6400000
set_option backward.isDefEq.respectTransparency false

universe u

structure OpenModification (X : Scheme.{u}) where
  baseOpen : Scheme.{u}
  localModel : Scheme.{u}
  baseInclusion : baseOpen ⟶ X
  localMap : localModel ⟶ baseOpen
  outside : X.Opens
  baseInclusion_open : IsOpenImmersion baseInclusion
  cover : letI := baseInclusion_open; baseInclusion.opensRange ⊔ outside = ⊤
  overlap_iso : IsIso (localMap ∣_ (baseInclusion ⁻¹ᵁ outside))

namespace OpenModification

variable {X : Scheme.{u}} (M : OpenModification X)

instance : IsOpenImmersion M.baseInclusion := M.baseInclusion_open

abbrev commonOpen : M.baseOpen.Opens := M.baseInclusion ⁻¹ᵁ M.outside

instance : IsIso (M.localMap ∣_ M.commonOpen) := M.overlap_iso

def commonToLocal : M.commonOpen.toScheme ⟶ M.localModel :=
  inv (M.localMap ∣_ M.commonOpen) ≫ (M.localMap ⁻¹ᵁ M.commonOpen).ι

def commonToOutside : M.commonOpen.toScheme ⟶ M.outside.toScheme :=
  M.baseInclusion ∣_ M.outside

instance : IsOpenImmersion M.commonToLocal := by
  unfold commonToLocal
  infer_instance

instance : IsOpenImmersion M.commonToOutside := by
  unfold commonToOutside
  infer_instance

theorem commonToLocal_over :
    M.commonToLocal ≫ M.localMap = M.commonOpen.ι := by
  rw [commonToLocal,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc]

theorem commonToOutside_over :
    M.commonToOutside ≫ M.outside.ι = M.commonOpen.ι ≫ M.baseInclusion :=
  morphismRestrict_ι _ _

theorem commonToLocal_opens :
    M.commonToLocal.opensRange = M.localMap ⁻¹ᵁ M.commonOpen := by
  change (inv (M.localMap ∣_ M.commonOpen) ≫ (M.localMap ⁻¹ᵁ M.commonOpen).ι).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso,Scheme.Opens.opensRange_ι]

def model (b : Bool) : Scheme.{u} := if b then M.outside.toScheme else M.localModel

def commonToModel (b : Bool) : M.commonOpen.toScheme ⟶ M.model b := by
  cases b
  · exact M.commonToLocal
  · exact M.commonToOutside

instance (b : Bool) : IsOpenImmersion (M.commonToModel b) := by
  cases b
  · exact inferInstanceAs (IsOpenImmersion M.commonToLocal)
  · exact inferInstanceAs (IsOpenImmersion M.commonToOutside)

def modelToBase (b : Bool) : M.model b ⟶ X := by
  cases b
  · exact M.localMap ≫ M.baseInclusion
  · exact M.outside.ι

theorem commonToBase_eq (b : Bool) :
    M.commonToModel b ≫ M.modelToBase b = M.commonOpen.ι ≫ M.baseInclusion := by
  cases b
  · change M.commonToLocal ≫ M.localMap ≫ M.baseInclusion = _
    rw [← Category.assoc,M.commonToLocal_over]
  · exact M.commonToOutside_over

def diagram : WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan M.commonOpen.toScheme M.model M.commonToModel

instance {a b : WidePushoutShape Bool} (f : a ⟶ b) : IsOpenImmersion (M.diagram.map f) := by
  cases f with
  | id a =>
    change IsOpenImmersion (𝟙 _)
    infer_instance
  | init b => exact inferInstanceAs (IsOpenImmersion (M.commonToModel b))

abbrev globalModel := colimit M.diagram

def modelInclusion (b : Bool) : M.model b ⟶ M.globalModel :=
  colimit.ι M.diagram (some b)

instance (b : Bool) : IsOpenImmersion (M.modelInclusion b) :=
  inferInstanceAs (IsOpenImmersion ((Scheme.IsLocallyDirected.openCover M.diagram).f (some b)))

private def cocone : Cocone M.diagram :=
  WidePushoutShape.mkCocone (M.commonOpen.ι ≫ M.baseInclusion) M.modelToBase M.commonToBase_eq

def toBase : M.globalModel ⟶ X :=
  colimit.desc M.diagram M.cocone

@[reassoc]
theorem modelInclusion_toBase (b : Bool) :
    M.modelInclusion b ≫ M.toBase = M.modelToBase b :=
  colimit.ι_desc M.cocone (some b)

theorem commonToModel_comp (b : Bool) :
    M.commonToModel b ≫ M.modelInclusion b = colimit.ι M.diagram none :=
  colimit.w M.diagram (WidePushoutShape.Hom.init b)

abbrev localInclusion : M.localModel ⟶ M.globalModel := M.modelInclusion false

abbrev outsideInclusion : M.outside.toScheme ⟶ M.globalModel := M.modelInclusion true

theorem commonToModels_eq :
    M.commonToLocal ≫ M.localInclusion = M.commonToOutside ≫ M.outsideInclusion :=
  (M.commonToModel_comp false).trans (M.commonToModel_comp true).symm

theorem modelInclusions_cover (x : M.globalModel) :
    (∃ y, M.localInclusion y = x) ∨ (∃ y, M.outsideInclusion y = x) := by
  obtain ⟨i,y,hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective M.diagram x
  cases i with
  | none =>
    left
    refine ⟨M.commonToLocal y,?_⟩
    exact (congrArg (fun f => f y) (M.commonToModel_comp false)).trans hy
  | some i =>
    cases i
    · exact Or.inl ⟨y,hy⟩
    · exact Or.inr ⟨y,hy⟩

theorem localInclusion_preimage :
    M.toBase ⁻¹ᵁ M.baseInclusion.opensRange = M.localInclusion.opensRange := by
  ext x
  rcases M.modelInclusions_cover x with ⟨p,rfl⟩ | ⟨q,rfl⟩
  · refine ⟨fun _ => ⟨p,rfl⟩,fun _ => ⟨M.localMap p,?_⟩⟩
    exact (congrArg (fun f : M.localModel ⟶ X => f p) (M.modelInclusion_toBase false)).symm
  · constructor
    · rintro ⟨p,hp⟩
      have he : M.baseInclusion p = M.outside.ι q :=
        hp.trans (congrArg (fun f : M.outside.toScheme ⟶ X => f q) (M.modelInclusion_toBase true))
      have hq : p ∈ M.commonOpen := by
        change M.baseInclusion p ∈ M.outside
        rw [he]
        exact q.property
      let a : M.commonOpen.toScheme := ⟨p,hq⟩
      have ha : M.commonToOutside a = q := by
        apply M.outside.ι.isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply,M.commonToOutside_over,Scheme.Hom.comp_apply]
        exact he
      refine ⟨M.commonToLocal a,?_⟩
      rw [← Scheme.Hom.comp_apply,M.commonToModels_eq,Scheme.Hom.comp_apply]
      exact congrArg M.outsideInclusion ha
    · rintro ⟨p,hp⟩
      refine ⟨M.localMap p,?_⟩
      rw [← hp]
      exact (congrArg (fun f : M.localModel ⟶ X => f p) (M.modelInclusion_toBase false)).symm

theorem outsideInclusion_preimage :
    M.toBase ⁻¹ᵁ M.outside.ι.opensRange = M.outsideInclusion.opensRange := by
  ext x
  rcases M.modelInclusions_cover x with ⟨p,rfl⟩ | ⟨q,rfl⟩
  · constructor
    · rintro ⟨q,hq⟩
      have he : M.outside.ι q = M.baseInclusion (M.localMap p) :=
        hq.trans (congrArg (fun f : M.localModel ⟶ X => f p) (M.modelInclusion_toBase false))
      have hP : p ∈ M.commonToLocal.opensRange := by
        rw [M.commonToLocal_opens]
        change M.baseInclusion (M.localMap p) ∈ M.outside
        rw [← he]
        exact q.property
      obtain ⟨a,ha⟩ := hP
      refine ⟨M.commonToOutside a,?_⟩
      rw [← Scheme.Hom.comp_apply,← M.commonToModels_eq,Scheme.Hom.comp_apply]
      exact congrArg M.localInclusion ha
    · rintro ⟨q,hq⟩
      refine ⟨q,?_⟩
      rw [← hq]
      exact (congrArg (fun f : M.outside.toScheme ⟶ X => f q) (M.modelInclusion_toBase true)).symm
  · refine ⟨fun _ => ⟨q,rfl⟩,fun _ => ⟨q,?_⟩⟩
    exact (congrArg (fun f : M.outside.toScheme ⟶ X => f q) (M.modelInclusion_toBase true)).symm

theorem local_isPullback : IsPullback M.localInclusion M.localMap M.toBase M.baseInclusion :=
  (IsOpenImmersion.isPullback M.localMap M.localInclusion M.baseInclusion M.toBase
    (M.modelInclusion_toBase false) M.localInclusion_preimage).flip

theorem outside_isPullback : IsPullback M.outsideInclusion (𝟙 M.outside.toScheme) M.toBase M.outside.ι :=
  (IsOpenImmersion.isPullback (𝟙 M.outside.toScheme) M.outsideInclusion M.outside.ι M.toBase
    ((M.modelInclusion_toBase true).trans (Category.id_comp _).symm) M.outsideInclusion_preimage).flip

def baseCover : X.OpenCover where
  I₀ := Bool
  X b := if b then M.outside.toScheme else M.baseOpen
  f b := by cases b; exact M.baseInclusion; exact M.outside.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_,fun b => by cases b <;> infer_instance⟩
    rcases (M.cover.ge (Set.mem_univ x)) with hx | hx
    · obtain ⟨p,hp⟩ := hx
      exact ⟨false,p,hp⟩
    · exact ⟨true,⟨x,hx⟩,rfl⟩

instance toBase_isProper [IsProper M.localMap] : IsProper M.toBase := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) M.baseCover).mpr
  intro b
  change Bool at b
  cases b
  · change IsProper (pullback.snd M.toBase M.baseInclusion)
    rw [← (Iso.inv_comp_eq M.local_isPullback.isoPullback).mpr M.local_isPullback.isoPullback_hom_snd.symm]
    infer_instance
  · change IsProper (pullback.snd M.toBase M.outside.ι)
    rw [← (Iso.inv_comp_eq M.outside_isPullback.isoPullback).mpr M.outside_isPullback.isoPullback_hom_snd.symm]
    infer_instance

#print axioms local_isPullback
#print axioms outside_isPullback
#print axioms toBase_isProper

end OpenModification
end
end Mumford.Cubic.Toric
