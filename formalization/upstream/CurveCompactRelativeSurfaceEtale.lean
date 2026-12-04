import MumfordUpstream.CurveCompactRelativeSurface

/-! The compact surface model has its original finite étale map on the
whole selected family open. -/

namespace MumfordUpstream.CurveSmoothRelativeProductModel

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Betti

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {X Y U : Scheme.{0}} (F : X ⟶ Y) (V : Y.Opens)
  (r : U ⟶ V.toScheme) (j : U ⟶ X) (h : IsPullback r j V.ι F)

/-- The exact preserving square identifies the intrinsic restriction of
the compact morphism with the original finite étale scheme morphism. -/
def compactRestrictionArrowIso : Arrow.mk r ≅ Arrow.mk (F ∣_ V) := by
  let e := h.flip.isoPullback
  let Z := (morphismRestrictOpensRange F V.ι)
  have hV : V.ι.opensRange = V := by
    apply Opens.ext
    exact Scheme.Opens.range_ι V
  let G : Arrow.mk r ≅ Arrow.mk (pullback.snd F V.ι) :=
    Arrow.isoMk e (Iso.refl _) (by
      change e.hom ≫ pullback.snd F V.ι = r ≫ 𝟙 _
      rw [Category.comp_id, h.flip.isoPullback_hom_snd])
  rw [hV] at Z
  exact G ≪≫ Z.symm

include h in
/-- Finite étaleness transports to the literal preserving-model open. -/
theorem compactRestriction_finite_etale [IsFinite r] [Etale r] : IsFinite (F ∣_ V) ∧ Etale (F ∣_ V) :=
  ⟨(MorphismProperty.arrow_mk_iso_iff (P := @IsFinite) (compactRestrictionArrowIso F V r j h)).mp inferInstance,
    (MorphismProperty.arrow_mk_iso_iff (P := @Etale) (compactRestrictionArrowIso F V r j h)).mp inferInstance⟩

#print axioms compactRestriction_finite_etale

end
end MumfordUpstream.CurveSmoothRelativeProductModel
