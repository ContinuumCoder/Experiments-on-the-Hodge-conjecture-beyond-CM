import Mumford.RationalCoefficientSheaves

/-! # Maps of rational sheaves are determined by their additive maps -/

namespace MumfordUpstream.RationalCoefficientFullFaithfulness

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : TopCat.{0})

private abbrev V := rationalSheafForget X

private def liftAdditive {A B : RationalSheaves X} (f : (V X).obj A ⟶ (V X).obj B) : A ⟶ B :=
  ⟨{
    app W := ModuleCat.ofHom (AddMonoidHom.toRatLinearMap (show A.presheaf.obj W →+ B.presheaf.obj W from
      (f.hom.app W).hom))
    naturality W W' h := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact ConcreteCategory.congr_hom (f.hom.naturality h) x }⟩

private theorem liftAdditive_forget {A B : RationalSheaves X} (f : (V X).obj A ⟶ (V X).obj B) :
    (V X).map (liftAdditive X f) = f := by
  apply Sheaf.hom_ext_iff.mpr
  ext W : 2
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  rfl

/-- An additive natural transformation between rational sheaves is already
rationally linear, since division by every nonzero integer is unique. -/
def rationalSheafForget_fullyFaithful : (V X).FullyFaithful where
  preimage := liftAdditive X
  map_preimage := liftAdditive_forget X
  preimage_map f := by
    apply Sheaf.hom_ext_iff.mpr
    ext W : 2
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

#print axioms rationalSheafForget_fullyFaithful

end

end MumfordUpstream.RationalCoefficientFullFaithfulness
