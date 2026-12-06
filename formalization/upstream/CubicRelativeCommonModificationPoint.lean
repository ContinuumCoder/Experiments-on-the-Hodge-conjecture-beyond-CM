import MumfordUpstream.CubicRelativeCommonModification

/-! A section of the common affine étale neighborhood lifts every geometric point above that section. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

variable {R P B : Type} [CommRing R] [CommRing P] [CommRing B]

/-- The chosen relative lift of the center gives a lift above every complex
point of the modification lying over that section. -/
theorem lift_geometricPoint_of_commonCenterSection
    {X Y M : Scheme.{0}} (a : Y ⟶ M) (π : Y ⟶ Spec (CommRingCat.of B)) (m : M ⟶ X)
    (j : Spec (CommRingCat.of P) ⟶ X) (g : P →+* B)
    (ha : IsPullback a π m (Spec.map (CommRingCat.ofHom g) ≫ j))
    (point : B →+* R) (e : P →+* R) (hSection : point.comp g = e)
    (η : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of R))
    (y : Spec (CommRingCat.of ℂ) ⟶ M) (hy : y ≫ m = η ≫ Spec.map (CommRingCat.ofHom e) ≫ j) :
    ∃ y' : Spec (CommRingCat.of ℂ) ⟶ Y,
      y' ≫ a = y ∧ y' ≫ π = η ≫ Spec.map (CommRingCat.ofHom point) := by
  let z := η ≫ Spec.map (CommRingCat.ofHom point)
  have hz : z ≫ Spec.map (CommRingCat.ofHom g) ≫ j = η ≫ Spec.map (CommRingCat.ofHom e) ≫ j := by
    dsimp only [z]
    rw [Category.assoc,← Category.assoc (Spec.map _) (Spec.map _),← Spec.map_comp,← CommRingCat.ofHom_comp,hSection]
  have h : y ≫ m = z ≫ (Spec.map (CommRingCat.ofHom g) ≫ j) := hy.trans hz.symm
  exact ⟨ha.lift y z h,ha.lift_fst y z h,ha.lift_snd y z h⟩

#print axioms lift_geometricPoint_of_commonCenterSection

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
