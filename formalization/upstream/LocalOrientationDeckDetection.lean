import MumfordUpstream.DerivedExactCohomologyFunctor

/-! # A common regular orientation quotient detects equivariance -/

namespace MumfordUpstream.LocalOrientationDeckDetection

open CategoryTheory CategoryTheory.Limits
open MumfordUpstream.DerivedExactCohomologyFunctor

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (P : C ⥤ C) (R : C ⥤ D) (Q : D ⥤ D) [P.Additive] [R.Additive]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  (η : P ⋙ R ≅ R ⋙ Q)
include η

private theorem restriction_orientation_square {U A B : C}
    (p : U ⟶ A) (q : U ⟶ B) [Epi (R.map p)] (k : A ⟶ B)
    (a : A ⟶ P.obj A) (b : B ⟶ P.obj B) (c : U ⟶ P.obj U)
    (ha : p ≫ a = c ≫ P.map p) (hb : q ≫ b = c ≫ P.map q)
    (h : R.map p ≫ R.map k = R.map q) : R.map (k ≫ b) = R.map (a ≫ P.map k) := by
  have h₀ : R.map (p ≫ k) = R.map q := (R.map_comp p k).trans h
  have hn (v : U ⟶ B) : R.map (P.map v) ≫ η.hom.app B = η.hom.app U ≫ Q.map (R.map v) := η.hom.naturality v
  apply (cancel_epi (R.map p)).mp
  apply (cancel_mono (η.hom.app B)).mp
  calc
    _ = R.map (p ≫ k) ≫ R.map b ≫ η.hom.app B := by simp only [R.map_comp, Category.assoc]
    _ = R.map (q ≫ b) ≫ η.hom.app B := by rw [h₀, R.map_comp, Category.assoc]
    _ = R.map c ≫ η.hom.app U ≫ Q.map (R.map q) := by rw [hb, R.map_comp, Category.assoc, hn]
    _ = R.map c ≫ R.map (P.map (p ≫ k)) ≫ η.hom.app B := by rw [← h₀, ← hn]
    _ = (R.map (c ≫ P.map p) ≫ R.map (P.map k)) ≫ η.hom.app B := by
      simp only [P.map_comp, R.map_comp, Category.assoc]
    _ = _ := by rw [← ha]; simp only [R.map_comp, Category.assoc]

private abbrev H := DerivedCategory.Plus.homologyFunctor C
private abbrev T := R.rightDerivedFunctorPlus
private abbrev F := P.rightDerivedFunctorPlus
private abbrev HR (n : ℤ) := T R ⋙ DerivedCategory.Plus.homologyFunctor D n

/-- The two actual deck maps agree on the restricted cohomology whenever
the specified comparison preserves a common epimorphic orientation. -/
theorem restrictedDerivedDeckSquare_of_orientation (n : ℤ)
    {A B : DerivedCategory.Plus C} (f : A ⟶ B) (a : A ⟶ (F P).obj A) (b : B ⟶ (F P).obj B)
    {U : C} (c : U ⟶ P.obj U) (p : U ⟶ (H n).obj A) (q : U ⟶ (H n).obj B)
    [Epi (R.map p)]
    (ha : p ≫ (H n).map a ≫ (derivedExactCohomologyNatIso P n).hom.app A = c ≫ P.map p)
    (hb : q ≫ (H n).map b ≫ (derivedExactCohomologyNatIso P n).hom.app B = c ≫ P.map q)
    (h : R.map p ≫ R.map ((H n).map f) = R.map q) : (HR R n).map (f ≫ b) = (HR R n).map (a ≫ (F P).map f) := by
  let χ := (derivedExactCohomologyNatIso P n).hom
  let ψ := (derivedExactCohomologyNatIso R n).hom
  let v := ((derivedExactCohomologyNatIso R n).app ((F P).obj B))
  let w := R.mapIso ((derivedExactCohomologyNatIso P n).app B)
  have hx : R.map ((H n).map f ≫ ((H n).map b ≫ χ.app B)) =
      R.map (((H n).map a ≫ χ.app A) ≫ P.map ((H n).map f)) :=
    restriction_orientation_square P R Q η p q ((H n).map f) _ _ c ha hb h
  have hn : (H n).map ((F P).map f) ≫ χ.app B = χ.app A ≫ P.map ((H n).map f) := χ.naturality f
  have h₀ : (H n).map (f ≫ b) ≫ χ.app B = (H n).map f ≫ ((H n).map b ≫ χ.app B) := by
    rw [(H n).map_comp, Category.assoc]
  have h₁ : (H n).map (a ≫ (F P).map f) ≫ χ.app B = ((H n).map a ≫ χ.app A) ≫ P.map ((H n).map f) := by
    rw [(H n).map_comp, Category.assoc, hn, Category.assoc]
  have h₂ : R.map ((H n).map (f ≫ b) ≫ χ.app B) = R.map ((H n).map (a ≫ (F P).map f) ≫ χ.app B) := by
    rw [h₀, h₁, hx]
  apply (cancel_mono (v.hom ≫ w.hom)).mp
  change (HR R n).map (f ≫ b) ≫ ψ.app ((F P).obj B) ≫ w.hom =
    (HR R n).map (a ≫ (F P).map f) ≫ ψ.app ((F P).obj B) ≫ w.hom
  rw [← Category.assoc, ψ.naturality (f ≫ b), ← Category.assoc,
    ψ.naturality (a ≫ (F P).map f), Category.assoc, Category.assoc]
  change ψ.app A ≫ R.map ((H n).map (f ≫ b)) ≫ R.map (χ.app B) =
    ψ.app A ≫ R.map ((H n).map (a ≫ (F P).map f)) ≫ R.map (χ.app B)
  exact congrArg (ψ.app A ≫ ·) ((R.map_comp _ _).symm.trans (h₂.trans (R.map_comp _ _)))

#print axioms restrictedDerivedDeckSquare_of_orientation

end

end MumfordUpstream.LocalOrientationDeckDetection
