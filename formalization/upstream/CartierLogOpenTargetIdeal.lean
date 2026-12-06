import MumfordUpstream.CartierLogNormalizedOpenRestriction

/-! The canonical restriction identifies the same log module when
the target Cartier ideal is written with a unit factor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)

variable {X Y : Over complexBase} (f : X ⟶ Y) [IsOpenImmersion f.left]
  {C : Y.left.IdealSheafData} {D D' : X.left.IdealSheafData}
  (hC : Inv C) (hD : Inv D) (hD' : Inv D') (e : D = D')

def cartierLogTargetIdealIso (q : ℕ) :
    cartierLogModule X D.subschemeι q hD ≅ cartierLogModule X D'.subschemeι q hD' := by
  subst D'
  exact Iso.refl _

theorem cartierLogNormalizedOpenRestrictionIso_targetIdeal
    (hB : Opens.IsBasis (Set.range (fun U : CartierLogOpenAffineChart (C := C) (D := D) f => U.key.1)))
    (hB' : Opens.IsBasis (Set.range (fun U : CartierLogOpenAffineChart (C := C) (D := D') f => U.key.1)))
    (q : ℕ) :
    (cartierLogNormalizedOpenRestrictionIso f hC hD hB q).hom ≫
      (cartierLogTargetIdealIso hD hD' e q).hom =
      (cartierLogNormalizedOpenRestrictionIso f hC hD' hB' q).hom := by
  subst D'
  exact Category.comp_id _

#print axioms cartierLogNormalizedOpenRestrictionIso_targetIdeal

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
