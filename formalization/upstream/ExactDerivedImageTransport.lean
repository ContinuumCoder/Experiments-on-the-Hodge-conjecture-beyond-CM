import MumfordUpstream.DerivedExactCohomologyFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-! An exact functor transports the image of a map on cohomology. -/

namespace MumfordUpstream.ExactDerivedImageTransport

open CategoryTheory CategoryTheory.Limits
open MumfordUpstream.DerivedExactCohomologyFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] strongEpi_of_epi

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Preserve the actual image factorization through an exact functor
and a commutative square with invertible vertical arrows. -/
def exactImageIso {A B : C} {A' B' : D} {v : A ⟶ B} {w : A' ⟶ B'}
    (e : F.obj A ≅ A') (u : F.obj B ≅ B') (h : F.map v ≫ u.hom = e.hom ≫ w) :
    F.obj (image v) ≅ image w := by
  let p := e.inv ≫ F.map (factorThruImage v)
  let i := F.map (image.ι v) ≫ u.hom
  have hp : p ≫ i = w := by
    change (e.inv ≫ F.map (factorThruImage v)) ≫ (F.map (image.ι v) ≫ u.hom) = w
    simp only [Category.assoc]
    rw [← F.map_comp_assoc, image.fac, h, e.inv_hom_id_assoc]
  let : Epi p := by dsimp only [p]; infer_instance
  let : Mono i := by dsimp only [i]; infer_instance
  exact image.isoStrongEpiMono p i hp

theorem exactImageIso_hom_ι {A B : C} {A' B' : D} {v : A ⟶ B} {w : A' ⟶ B'}
    (e : F.obj A ≅ A') (u : F.obj B ≅ B') (h : F.map v ≫ u.hom = e.hom ≫ w) :
    (exactImageIso F e u h).hom ≫ image.ι w = F.map (image.ι v) ≫ u.hom := by
  unfold exactImageIso
  apply image.isoStrongEpiMono_hom_comp_ι

theorem exactImageIso_factor {A B : C} {A' B' : D} {v : A ⟶ B} {w : A' ⟶ B'}
    (e : F.obj A ≅ A') (u : F.obj B ≅ B') (h : F.map v ≫ u.hom = e.hom ≫ w) :
    F.map (factorThruImage v) ≫ (exactImageIso F e u h).hom = e.hom ≫ factorThruImage w := by
  apply (cancel_mono (image.ι w)).mp
  rw [Category.assoc, exactImageIso_hom_ι, ← F.map_comp_assoc, image.fac, Category.assoc, image.fac, h]

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [F.Additive]

private abbrev H₀ (n : ℤ) := DerivedCategory.Plus.homologyFunctor C n
private abbrev H₁ (n : ℤ) := DerivedCategory.Plus.homologyFunctor D n

/-- The cohomology isomorphism obtained by deriving an exact functor
and then identifying the target derived object. -/
def exactCohomologyIso (n : ℤ) {A : DerivedCategory.Plus C} {B : DerivedCategory.Plus D}
    (e : F.rightDerivedFunctorPlus.obj A ≅ B) :
    F.obj ((H₀ (C := C) n).obj A) ≅ (H₁ (D := D) n).obj B :=
  (derivedExactCohomologyNatIso F n).symm.app A ≪≫ (H₁ (D := D) n).mapIso e

theorem exactCohomologyIso_square (n : ℤ)
    {A B : DerivedCategory.Plus C} {A' B' : DerivedCategory.Plus D}
    {v : A ⟶ B} {w : A' ⟶ B'} (e : F.rightDerivedFunctorPlus.obj A ≅ A')
    (u : F.rightDerivedFunctorPlus.obj B ≅ B')
    (h : F.rightDerivedFunctorPlus.map v ≫ u.hom = e.hom ≫ w) :
    F.map ((H₀ (C := C) n).map v) ≫ (exactCohomologyIso F n u).hom =
      (exactCohomologyIso F n e).hom ≫ (H₁ (D := D) n).map w := by
  let H := H₁ (D := D) n
  let η := (derivedExactCohomologyNatIso F n).inv
  have hn : F.map ((H₀ (C := C) n).map v) ≫ η.app B =
      η.app A ≫ H.map (F.rightDerivedFunctorPlus.map v) := η.naturality v
  change F.map ((H₀ (C := C) n).map v) ≫ (η.app B ≫ H.map u.hom) =
    (η.app A ≫ H.map e.hom) ≫ H.map w
  rw [← Category.assoc, hn]
  simp only [Category.assoc, ← H.map_comp, h]

/-- The exact restriction of the native cohomology image is the image
of the new morphism, under the given square of derived maps. -/
def exactDerivedImageIso (n : ℤ)
    {A B : DerivedCategory.Plus C} {A' B' : DerivedCategory.Plus D}
    {v : A ⟶ B} {w : A' ⟶ B'} (e : F.rightDerivedFunctorPlus.obj A ≅ A')
    (u : F.rightDerivedFunctorPlus.obj B ≅ B')
    (h : F.rightDerivedFunctorPlus.map v ≫ u.hom = e.hom ≫ w) :
    F.obj (image ((H₀ (C := C) n).map v)) ≅ image ((H₁ (D := D) n).map w) :=
  exactImageIso F (exactCohomologyIso F n e) (exactCohomologyIso F n u)
    (exactCohomologyIso_square F n e u h)

theorem exactDerivedImageIso_factor (n : ℤ)
    {A B : DerivedCategory.Plus C} {A' B' : DerivedCategory.Plus D}
    {v : A ⟶ B} {w : A' ⟶ B'} (e : F.rightDerivedFunctorPlus.obj A ≅ A')
    (u : F.rightDerivedFunctorPlus.obj B ≅ B')
    (h : F.rightDerivedFunctorPlus.map v ≫ u.hom = e.hom ≫ w) :
    F.map (factorThruImage ((H₀ (C := C) n).map v)) ≫ (exactDerivedImageIso F n e u h).hom =
      (exactCohomologyIso F n e).hom ≫ factorThruImage ((H₁ (D := D) n).map w) :=
  exactImageIso_factor F (exactCohomologyIso F n e) (exactCohomologyIso F n u) _

#print axioms exactDerivedImageIso
#print axioms exactDerivedImageIso_factor

end
end MumfordUpstream.ExactDerivedImageTransport
