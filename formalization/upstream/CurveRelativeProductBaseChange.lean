import MumfordUpstream.CurveSmoothRelativeProductModel

/-! Base change of a literal relative product when only the covering
factor is initially presented on the parameter open. -/

namespace MumfordUpstream.CurveRelativeProductBaseChange

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {E X S T U : Scheme.{0}} (a : E ⟶ S) (b : X ⟶ S)
  (i : T ⟶ E) (q : T ⟶ U) (k : U ⟶ S) (hi : IsPullback q i k a)

/-- The map from the affine fibre product to the original relative
product, built from its two projections. -/
def mapToRelative : pullback (q ≫ k) b ⟶ pullback a b :=
  pullback.lift (pullback.fst (q ≫ k) b ≫ i) (pullback.snd (q ≫ k) b)
    (by rw [Category.assoc, ← hi.w]; exact pullback.condition)

@[reassoc] theorem mapToRelative_fst :
    mapToRelative a b i q k hi ≫ pullback.fst a b = pullback.fst (q ≫ k) b ≫ i :=
  pullback.lift_fst _ _ _

@[reassoc] theorem mapToRelative_snd :
    mapToRelative a b i q k hi ≫ pullback.snd a b = pullback.snd (q ≫ k) b :=
  pullback.lift_snd _ _ _

/-- Forming the relative product and restricting the parameter commute;
the square keeps the original projection to the compact family. -/
theorem mapToRelative_isPullback :
    IsPullback (pullback.fst (q ≫ k) b ≫ q) (mapToRelative a b i q k hi) k (pullback.snd a b ≫ b) := by
  let m := mapToRelative a b i q k hi
  have h₁ : IsPullback (m ≫ pullback.snd a b) (pullback.fst (q ≫ k) b) b (i ≫ a) := by
    rw [show m ≫ pullback.snd a b = _ from mapToRelative_snd a b i q k hi, ← hi.w]
    exact (IsPullback.of_hasPullback (q ≫ k) b).flip
  have h₂ := h₁.of_right (show m ≫ pullback.fst a b = _ from mapToRelative_fst a b i q k hi)
    (IsPullback.of_hasPullback a b).flip
  simpa only [pullback.condition] using h₂.flip.paste_horiz hi

variable [IsOpenImmersion k]

instance mapToRelative_isOpenImmersion : IsOpenImmersion (mapToRelative a b i q k hi) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (mapToRelative_isPullback a b i q k hi)
    inferInstance

/-- The relative product on the selected open is literally the open
inverse image of the chosen open of X. -/
theorem mapToRelative_range : Set.range (mapToRelative a b i q k hi) =
    Set.range (((pullback.snd a b) ⁻¹ᵁ (b ⁻¹ᵁ k.opensRange)).ι) := by
  let z := pullback.snd a b ≫ b
  let m := mapToRelative a b i q k hi
  let h := mapToRelative_isPullback a b i q k hi
  let e := h.isoPullback
  have hr : Set.range m = z ⁻¹ᵁ k.opensRange := by
    have hsurj : Function.Surjective h.isoPullback.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.forgetToTop.map e.hom)).2
    change Set.range (mapToRelative a b i q k hi) = _
    rw [← h.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr hsurj, Set.image_univ, IsOpenImmersion.range_pullbackSnd]
  change Set.range m = _
  rw [hr, Scheme.Opens.range_ι]
  rfl

def relativeProductRestrictIso :
    pullback (q ≫ k) b ≅ ((pullback.snd a b) ⁻¹ᵁ (b ⁻¹ᵁ k.opensRange)).toScheme :=
  IsOpenImmersion.isoOfRangeEq _ _ (mapToRelative_range a b i q k hi)

@[reassoc] theorem relativeProductRestrictIso_hom_inclusion :
    (relativeProductRestrictIso a b i q k hi).hom ≫
      ((pullback.snd a b) ⁻¹ᵁ (b ⁻¹ᵁ k.opensRange)).ι = mapToRelative a b i q k hi :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (mapToRelative_range a b i q k hi)

#print axioms relativeProductRestrictIso_hom_inclusion

end
end MumfordUpstream.CurveRelativeProductBaseChange
