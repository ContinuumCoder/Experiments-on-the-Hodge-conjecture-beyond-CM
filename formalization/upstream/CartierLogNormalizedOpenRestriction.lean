import MumfordUpstream.CartierLogOpenAffineTransitions
import MumfordUpstream.CartierLogOpenAffineBasis

/-! The actual Cartier logarithmic module restricts to the smaller
scheme as fractions in the same local equations. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000
set_option maxRecDepth 14000

private abbrev Inv {X E : Scheme.{0}} (c : E ⟶ X) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)

variable {X Y : Over complexBase} {C : Y.left.IdealSheafData} {D : X.left.IdealSheafData}
  (f : X ⟶ Y) [IsOpenImmersion f.left]
  (hC : Inv C.subschemeι) (hD : Inv D.subschemeι)

private abbrev R := Scheme.Modules.restrictFunctor f.left
private abbrev M (q : ℕ) := (R f).obj (cartierLogModule Y C.subschemeι q hC)
private abbrev N (q : ℕ) := cartierLogModule X D.subschemeι q hD
private abbrev Chart := CartierLogOpenAffineChart (C := C) (D := D) f
private abbrev W (U : Chart (C := C) (D := D) f) := U.key.1

variable (hB : Opens.IsBasis (Set.range (W (C := C) (D := D) f)))

private def logHom (q : ℕ) : M f hC q ⟶ N (X := X) hD q :=
  ModuleSheafBasisGluing.glue (W (C := C) (D := D) f) hB (M f hC q) (N hD q)
    (fun U => (U.restrictSections hC hD q).toModuleIso.hom)
    (fun U V h x => U.restrictSections_restrict V h hC hD q x)

private def logInv (q : ℕ) : N (X := X) hD q ⟶ M f hC q :=
  ModuleSheafBasisGluing.glue (W (C := C) (D := D) f) hB (N hD q) (M f hC q)
    (fun U => (U.restrictSections hC hD q).symm.toModuleIso.hom)
    (by
      intro U V h x
      let y := (U.restrictSections hC hD q).symm x
      apply (V.restrictSections hC hD q).injective
      change (V.restrictSections hC hD q)
        ((V.restrictSections hC hD q).symm ((N hD q).val.map (homOfLE h).op x)) =
        (V.restrictSections hC hD q) ((M f hC q).val.map (homOfLE h).op y)
      rw [LinearEquiv.apply_symm_apply, U.restrictSections_restrict V h hC hD q]
      change _ = (N hD q).val.map (homOfLE h).op
        ((U.restrictSections hC hD q) ((U.restrictSections hC hD q).symm x))
      rw [LinearEquiv.apply_symm_apply])

def cartierLogNormalizedOpenRestrictionIso (q : ℕ) : M f hC q ≅ N (X := X) hD q where
  hom := logHom f hC hD hB q
  inv := logInv f hC hD hB q
  hom_inv_id := by
    apply ModuleSheafBasisGluing.hom_ext (W (C := C) (D := D) f) hB _ _
    intro U x
    change (logInv f hC hD hB q).val.app (op U.key.1)
        ((logHom f hC hD hB q).val.app (op U.key.1) x) = x
    rw [logInv,logHom,ModuleSheafBasisGluing.glue_app,ModuleSheafBasisGluing.glue_app]
    exact (U.restrictSections hC hD q).symm_apply_apply x
  inv_hom_id := by
    apply ModuleSheafBasisGluing.hom_ext (W (C := C) (D := D) f) hB _ _
    intro U x
    change (logHom f hC hD hB q).val.app (op U.key.1)
      ((logInv f hC hD hB q).val.app (op U.key.1) x) = x
    rw [logInv,logHom,ModuleSheafBasisGluing.glue_app,ModuleSheafBasisGluing.glue_app]
    exact (U.restrictSections hC hD q).apply_symm_apply x

theorem cartierLogNormalizedOpenRestrictionIso_app (q : ℕ) (U : Chart (C := C) (D := D) f)
    (x : Γ(M f hC q,U.key.1)) :
    (cartierLogNormalizedOpenRestrictionIso f hC hD hB q).hom.val.app (op U.key.1) x =
      U.restrictSections hC hD q x := by
  change (logHom f hC hD hB q).val.app (op U.key.1) x = _
  rw [logHom, ModuleSheafBasisGluing.glue_app]
  rfl

theorem cartierLogNormalizedOpenRestrictionIso_comp_regular (q : ℕ) :
    (R f).map (regularToCartierLogModule Y C.subschemeι q hC) ≫
      (cartierLogNormalizedOpenRestrictionIso f hC hD hB q).hom =
    (Exterior.OpenSheaf.exteriorOpenSheafIso f q).hom ≫ regularToCartierLogModule X D.subschemeι q hD := by
  apply ModuleSheafBasisGluing.hom_ext (W (C := C) (D := D) f) hB _ _
  intro U x
  change (cartierLogNormalizedOpenRestrictionIso f hC hD hB q).hom.val.app (op U.key.1)
      (((R f).map (regularToCartierLogModule Y C.subschemeι q hC)).val.app (op U.key.1) x) =
    (regularToCartierLogModule X D.subschemeι q hD).val.app (op U.key.1)
      ((Exterior.OpenSheaf.exteriorOpenSheafIso f q).hom.val.app (op U.key.1) x)
  rw [cartierLogNormalizedOpenRestrictionIso_app]
  exact U.restrictSections_regular hC hD q x

#print axioms cartierLogNormalizedOpenRestrictionIso
#print axioms cartierLogNormalizedOpenRestrictionIso_comp_regular

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
