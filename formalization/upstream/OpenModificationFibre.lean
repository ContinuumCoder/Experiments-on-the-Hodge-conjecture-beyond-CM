import MumfordUpstream.OpenModificationComparison
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! A glued modification specializes by its affine Rees chart and its unchanged open complement. -/

namespace Mumford.Cubic.Toric.OpenModification

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

/-- An open cover description of a modification can be compared to the
fibre product as soon as the local modification and the open complement agree. -/
theorem exists_cartesian_of_local_fibre {X X' : Scheme.{0}} (f : X' ⟶ X)
    (M : OpenModification X) (N : OpenModification X')
    (a : N.baseOpen ⟶ M.baseOpen) (l : N.localModel ⟶ M.localModel)
    (hA : a ≫ M.baseInclusion = N.baseInclusion ≫ f)
    (hL : IsPullback l N.localMap M.localMap a) (hU : N.outside = f ⁻¹ᵁ M.outside) :
    ∃ g : N.globalModel ⟶ M.globalModel, IsPullback g N.toBase M.toBase f := by
  let Y := pullback M.toBase f
  let p : Y ⟶ X' := pullback.snd M.toBase f
  let q : Y ⟶ M.globalModel := pullback.fst M.toBase f
  have hB : IsPullback q p M.toBase f := IsPullback.of_hasPullback _ _
  have hA' : IsPullback (l ≫ M.localInclusion) N.localMap M.toBase (N.baseInclusion ≫ f) :=
    hA ▸ hL.paste_horiz M.local_isPullback
  let al := hB.lift (l ≫ M.localInclusion) (N.localMap ≫ N.baseInclusion) (by
    rw [Category.assoc]
    exact hA'.w)
  have ha : IsPullback al N.localMap p N.baseInclusion := by
    exact hA'.of_right' hB
  let w := M.outside
  let c : N.outside.toScheme ⟶ M.outside.toScheme := ((X').isoOfEq hU).hom ≫ (f ∣_ w)
  have hc : c ≫ w.ι = N.outside.ι ≫ f := by
    rw [Category.assoc,morphismRestrict_ι,← Category.assoc,Scheme.isoOfEq_hom_ι]
  have hO : IsPullback (c ≫ M.outsideInclusion) (𝟙 N.outside.toScheme) M.toBase (N.outside.ι ≫ f) := by
    have hId : IsPullback c (𝟙 N.outside.toScheme) (𝟙 M.outside.toScheme) c := IsPullback.of_vert_isIso (by simp)
    rw [← hc]
    exact hId.paste_horiz M.outside_isPullback
  let b := hB.lift (c ≫ M.outsideInclusion) N.outside.ι (hO.w.trans (Category.id_comp _))
  have hb : IsPullback b (𝟙 N.outside.toScheme) p N.outside.ι := by
    have h := hO.of_right' hB
    simpa only [Category.id_comp,b] using h
  obtain ⟨e,he⟩ := N.exists_iso_of_cartesian_charts p al b ha hb
  refine ⟨e.hom ≫ q, hB.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · simp
  · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,← he,Iso.inv_hom_id_assoc]
  · simp
  · simp

/-- The image of a section in a point fibre is the inverse image of its
ambient image, by the carrier theorem for scheme fibre products. -/
theorem section_range_of_cartesian {A B X Y : Scheme.{0}} {a : A ⟶ B} {s : A ⟶ X} {t : B ⟶ Y}
    {f : X ⟶ Y} (h : IsPullback a s t f) : Set.range s = f ⁻¹' Set.range t := by
  rw [← h.isoPullback_hom_snd]
  change Set.range ((pullback.snd t f) ∘ h.isoPullback.hom) = f ⁻¹' Set.range t
  have hSurj : Function.Surjective h.isoPullback.hom := by
    intro y
    refine ⟨h.isoPullback.inv y,?_⟩
    exact congrArg (fun g : pullback t f ⟶ pullback t f => g y) h.isoPullback.inv_hom_id
  rw [Set.range_comp,Set.range_eq_univ.mpr hSurj,Set.image_univ]
  exact Scheme.Pullback.range_snd _ _

#print axioms exists_cartesian_of_local_fibre
#print axioms section_range_of_cartesian

end
end Mumford.Cubic.Toric.OpenModification
