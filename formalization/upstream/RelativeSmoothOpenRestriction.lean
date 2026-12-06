import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Smoothness on a target open can be read on any affine source
and target charts containing the point. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open AlgebraicGeometry CategoryTheory Limits Set

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem smooth_comp_open_landing_in_restriction {S X B : Scheme.{0}} (f : X ⟶ B)
    (j : S ⟶ X) [IsOpenImmersion j] (U : B.Opens)
    (hf : Smooth (f ∣_ U)) (hj : range j ⊆ (f ⁻¹ᵁ U : Set X)) : Smooth (j ≫ f) := by
  have hj' : range j ⊆ range (f ⁻¹ᵁ U).ι := Scheme.Opens.range_ι _ ▸ hj
  let k := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι j hj'
  have hk : k ≫ (f ⁻¹ᵁ U).ι = j := IsOpenImmersion.lift_fac _ _ _
  let : IsOpenImmersion (k ≫ (f ⁻¹ᵁ U).ι) := hk ▸ inferInstanceAs (IsOpenImmersion j)
  let : IsOpenImmersion k := IsOpenImmersion.of_comp k (f ⁻¹ᵁ U).ι
  let : Smooth (f ∣_ U) := hf
  have he : j ≫ f = k ≫ (f ∣_ U) ≫ U.ι := by
    rw [← hk, Category.assoc]
    exact congrArg (k ≫ ·) (isPullback_morphismRestrict f U).w.symm
  exact he ▸ inferInstanceAs (Smooth (k ≫ (f ∣_ U) ≫ U.ι))

theorem smooth_of_open_lift {X A B : Scheme.{0}} (a : A ⟶ B) [IsOpenImmersion a]
    (f : X ⟶ B) (g : X ⟶ A) (hg : g ≫ a = f) (hf : Smooth f) : Smooth g := by
  have h : IsPullback (𝟙 X) g f a := IsPullback.of_horiz_isIso_mono
    ⟨(Category.id_comp f).trans hg.symm⟩
  exact MorphismProperty.of_isPullback (P := @Smooth) h hf

#print axioms smooth_comp_open_landing_in_restriction
#print axioms smooth_of_open_lift

end
end MumfordUpstream.RelativeBoundaryCoordinates
