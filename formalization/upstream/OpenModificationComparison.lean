import Mumford.CubicSupportedModification
import OAI.AlgebraicGeometry.Resolution.Blowups.SupportedBlowupSmoothGluing
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! Two Cartesian charts specify the glued modification uniquely
over the ambient scheme. -/

namespace Mumford.Cubic.Toric.OpenModification

open AlgebraicGeometry CategoryTheory Limits
open OAI.AlgebraicGeometry.Resolution.Blowups.SupportedBlowupSmoothGluing.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem exists_iso_of_cartesian_charts {X Y : Scheme.{0}} (M : OpenModification X)
    (f : Y ⟶ X) (a : M.localModel ⟶ Y) (b : M.outside.toScheme ⟶ Y)
    (ha : IsPullback a M.localMap f M.baseInclusion)
    (hb : IsPullback b (𝟙 M.outside.toScheme) f M.outside.ι) :
    ∃ e : M.globalModel ≅ Y, e.hom ≫ f = M.toBase := by
  have hB : b ≫ f = M.outside.ι := hb.w.trans (Category.id_comp _)
  have hComm : (M.commonToLocal ≫ a) ≫ f = M.commonToOutside ≫ M.outside.ι := by
    rw [Category.assoc, ha.w, ← Category.assoc, M.commonToLocal_over, M.commonToOutside_over]
  let c := hb.lift (M.commonToLocal ≫ a) M.commonToOutside hComm
  have hc : c = M.commonToOutside := (Category.comp_id c).symm.trans (hb.lift_snd _ _ _)
  have he : M.commonToLocal ≫ a = M.commonToOutside ≫ b :=
    (hb.lift_fst _ _ _).symm.trans (congrArg (· ≫ b) hc)
  let A (j : Bool) : M.model j ⟶ Y := by
    cases j
    · exact a
    · exact b
  let C : Cocone M.diagram := WidePushoutShape.mkCocone (M.commonToOutside ≫ b) A (fun j => by
    cases j
    · exact he
    · rfl)
  let F := colimit.desc M.diagram C
  have h₀ : M.localInclusion ≫ F = a := colimit.ι_desc C (some false)
  have h₁ : M.outsideInclusion ≫ F = b := colimit.ι_desc C (some true)
  let S : M.globalModel.OpenCover := Scheme.Cover.mkOfCovers Bool M.model M.modelInclusion (fun y => by
    rcases M.modelInclusions_cover y with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩) (fun i => inferInstance)
  have hF : F ≫ f = M.toBase := by
    apply S.hom_ext
    intro i
    change M.modelInclusion i ≫ (F ≫ f) = M.modelInclusion i ≫ M.toBase
    rw [← Category.assoc, M.modelInclusion_toBase]
    cases i
    · exact (congrArg (· ≫ f) h₀).trans ha.w
    · exact (congrArg (· ≫ f) h₁).trans hB
  have hL : IsPullback M.localInclusion (𝟙 M.localModel) F a := by
    apply IsPullback.of_bot _ (h₀.trans (Category.id_comp _).symm) ha
    rw [Category.id_comp, hF]
    exact M.local_isPullback
  have hO : IsPullback M.outsideInclusion (𝟙 M.outside.toScheme) F b := by
    apply IsPullback.of_bot _ (h₁.trans (Category.id_comp _).symm) hb
    rw [Category.id_comp, hF]
    exact M.outside_isPullback
  let : IsOpenImmersion a := MorphismProperty.of_isPullback ha.flip inferInstance
  let : IsOpenImmersion b := MorphismProperty.of_isPullback hb.flip inferInstance
  have haR : a.opensRange = f ⁻¹ᵁ M.baseInclusion.opensRange :=
    opensRange_of_open_pullback a M.localMap f M.baseInclusion ha
  have hbR : b.opensRange = f ⁻¹ᵁ M.outside := by
    have H := opensRange_of_open_pullback b (𝟙 _) f M.outside.ι hb
    simpa only [Scheme.Opens.opensRange_ι] using H
  have hCover : a.opensRange ⊔ b.opensRange = ⊤ := by
    rw [haR,hbR,← Scheme.Hom.preimage_sup,M.cover,Scheme.Hom.preimage_top]
  let T : Y.OpenCover := Scheme.Cover.mkOfCovers Bool M.model A (fun y => by
    have hy : y ∈ a.opensRange ⊔ b.opensRange := hCover.ge (Set.mem_univ y)
    rcases hy with hy | hy
    · exact ⟨false,hy⟩
    · exact ⟨true,hy⟩) (by
    intro j
    cases j
    · exact inferInstanceAs (IsOpenImmersion a)
    · exact inferInstanceAs (IsOpenImmersion b))
  have hIso : IsIso F := by
    apply (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme) (f := F) T).mpr
    intro j
    cases j
    · change IsIso (pullback.snd F a)
      let : IsIso (hL.isoPullback.hom ≫ pullback.snd F a) := hL.isoPullback_hom_snd.symm ▸ inferInstance
      exact IsIso.of_isIso_comp_left hL.isoPullback.hom _
    · change IsIso (pullback.snd F b)
      let : IsIso (hO.isoPullback.hom ≫ pullback.snd F b) := hO.isoPullback_hom_snd.symm ▸ inferInstance
      exact IsIso.of_isIso_comp_left hO.isoPullback.hom _
  exact ⟨asIso F,hF⟩

#print axioms exists_iso_of_cartesian_charts

end

end Mumford.Cubic.Toric.OpenModification
