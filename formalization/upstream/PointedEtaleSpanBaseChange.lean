import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Base change preserves a pointed étale comparison with its marked opens. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X Y S B T K : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (i : B ⟶ S)
  (u : T ⟶ X) (v : T ⟶ Y) (hUV : u ≫ f = v ≫ g)

include hUV in
/-- Pull back the entire comparison diagram to the new base. The opens
and the complex point are read on exactly the original projections. -/
theorem exists_pointedEtaleSpan_baseChange [Etale u] [Etale v]
    {Y' : Scheme.{0}} (y₀ : Y' ⟶ Y) (yB : Y' ⟶ B) (hY : IsPullback y₀ yB g i)
    (x : K ⟶ pullback f i) (z : K ⟶ T) (hz : z ≫ u = x ≫ pullback.fst f i)
    (U : X.Opens) (V : Y.Opens) (hOpen : u ⁻¹ᵁ U = v ⁻¹ᵁ V) :
    ∃ (T' : Scheme.{0}) (a : T' ⟶ pullback f i) (b : T' ⟶ Y') (t : K ⟶ T'),
      Etale a ∧ Etale b ∧ t ≫ a = x ∧
      (t ≫ b) ≫ y₀ = z ≫ v ∧ a ≫ pullback.snd f i = b ≫ yB ∧
      a ⁻¹ᵁ ((pullback.fst f i) ⁻¹ᵁ U) = b ⁻¹ᵁ (y₀ ⁻¹ᵁ V) := by
  let l := u ≫ f
  let T' := pullback l i
  let p := pullback.fst l i
  let q := pullback.snd l i
  let a := pullback.lift (p ≫ u) q (by
    rw [Category.assoc]
    exact pullback.condition)
  have ha₀ : a ≫ pullback.fst f i = p ≫ u := pullback.lift_fst _ _ _
  have haB : a ≫ pullback.snd f i = q := pullback.lift_snd _ _ _
  let b := hY.lift (p ≫ v) q (by rw [Category.assoc,← hUV]; exact pullback.condition)
  have hb₀ : b ≫ y₀ = p ≫ v := hY.lift_fst _ _ _
  have hbB : b ≫ yB = q := hY.lift_snd _ _ _
  have hL : IsPullback q p i l := (IsPullback.of_hasPullback l i).flip
  have hOutA : IsPullback (a ≫ pullback.snd f i) p i (u ≫ f) := haB.symm ▸ hL
  have hOutB : IsPullback (b ≫ yB) p i (v ≫ g) := by
    rw [hbB,← hUV]
    exact hL
  have hA : IsPullback a p (pullback.fst f i) u := hOutA.of_right ha₀ (IsPullback.of_hasPullback f i).flip
  have hB : IsPullback b p y₀ v := hOutB.of_right hb₀ hY.flip
  have he : z ≫ l = (x ≫ pullback.snd f i) ≫ i := by
    change z ≫ u ≫ f = _
    rw [← Category.assoc, hz, Category.assoc, pullback.condition, Category.assoc]
  let t := pullback.lift z (x ≫ pullback.snd f i) he
  have ht₀ : t ≫ p = z := pullback.lift_fst _ _ _
  have htB : t ≫ q = x ≫ pullback.snd f i := pullback.lift_snd _ _ _
  have hta : t ≫ a = x := by
    apply pullback.hom_ext
    · rw [Category.assoc,ha₀,← Category.assoc,ht₀,hz]
    · rw [Category.assoc,haB,htB]
  refine ⟨T',a,b,t,MorphismProperty.of_isPullback hA.flip inferInstance,
    MorphismProperty.of_isPullback hB.flip inferInstance,hta,?_,haB.trans hbB.symm,?_⟩
  · rw [Category.assoc,hb₀,← Category.assoc,ht₀]
  · rw [← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage,ha₀,hb₀,
      Scheme.Hom.comp_preimage,Scheme.Hom.comp_preimage,hOpen]

#print axioms exists_pointedEtaleSpan_baseChange

end
end MumfordUpstream
