import MumfordUpstream.CubicAlgebraicFormsModel
import MumfordUpstream.CubicSimplePoleCech
import MumfordUpstream.CubicProjectiveSimplePoleSections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.IsoImage
import OAI.AlgebraicGeometry.SheafCohomology.AffineTwo

/-! # Čech comparison for actual twists of the native ambient forms -/

namespace MumfordUpstream.CubicAmbientFourFormCech

open AlgebraicGeometry CategoryTheory MonoidalCategory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicSimplePoleCech
open CubicProjectiveAbsoluteCharts CubicProjectiveSimplePoleSections CubicRelativeEuler
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.SheafCohomology OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

set_option backward.isDefEq.respectTransparency false in
private def pushforwardInverseRestrictionIso {X Y : Scheme.{0}} (e : X ≅ Y) (M : Y.Modules) :
    (Scheme.Modules.pushforward e.inv).obj M ≅ M.restrict e.hom :=
  ((LineBundle.IsoImage.restrictFunctorInverseIso e).app ((Scheme.Modules.pushforward e.inv).obj M)).symm ≪≫
    (Scheme.Modules.restrictFunctor e.hom).mapIso ((Scheme.Modules.restrictFunctorAdjCounitIso e.inv).app M)

set_option backward.isDefEq.respectTransparency false in
theorem acyclicOnOpen_of_acyclicOnModel {X Y : Scheme.{0}} (M : Y.Modules) (U : Y.Opens)
    (f : X ⟶ Y) [IsOpenImmersion f] (e : X ≅ U.toScheme) (he : e.hom ≫ U.ι = f)
    (n : ℕ) (h : Subsingleton (AffineH.Projective.H (M.restrict f) n)) :
    Subsingleton (AffineH.Projective.H (M.restrict U.ι) n) := by
  let E := pushforwardInverseRestrictionIso e (M.restrict U.ι) ≪≫
    ((Scheme.Modules.restrictFunctorComp e.hom U.ι).symm.app M) ≪≫
    (Scheme.Modules.restrictFunctorCongr he).app M
  let C := AffineH.Projective.zariskiFunctor X n
  have hp : Subsingleton (C.obj ((Scheme.Modules.pushforward e.inv).obj (M.restrict U.ι))) :=
    ⟨fun x y => (ConcreteCategory.bijective_of_isIso (C.mapIso E).hom).1 (@Subsingleton.elim _ h _ _)⟩
  let A := (SheafOfModules.toSheaf U.toScheme.ringCatSheaf).obj (M.restrict U.ι)
  let : Subsingleton (CategoryTheory.Sheaf.H
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} e.symm.hom.base).obj A) n) := hp
  exact AffineTwo.Projective.sheafH_subsingleton_of_iso e.symm A n

theorem ambientAcyclic_of_chartRestrictions (M : cubicAmbientScheme.Modules)
    (base : ∀ j n, Subsingleton (AffineH.Projective.H (M.restrict (chartImmersion j)) n))
    (intersection : ∀ n, Subsingleton (AffineH.Projective.H (M.restrict overlapImmersion) n))
    (n : ℕ) : Subsingleton (AffineH.Projective.H M n) := by
  apply sheafAcyclic_of_twoOpens M finiteOpen infinityOpen baseOpens_cover _ _ _ n
  · intro a
    apply acyclicOnOpen_of_acyclicOnModel M finiteOpen (chartImmersion false) (baseOpenIso false) _ a (base false a)
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  · intro a
    apply acyclicOnOpen_of_acyclicOnModel M infinityOpen (chartImmersion true) (baseOpenIso true) _ a (base true a)
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  · intro a
    apply acyclicOnOpen_of_acyclicOnModel M (finiteOpen ⊓ infinityOpen) overlapImmersion overlapOpenIso _ a (intersection a)
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

def ambientFourFormTwist (L : cubicAmbientScheme.Modules) : cubicAmbientScheme.Modules :=
  ambientAbsoluteFourForms ⊗ L

def ambientFourFormTwist_affineComparison (L : cubicAmbientScheme.Modules) (j : Bool)
    (e : L.restrict (chartImmersion j) ≅ relativeTwist chartBase 3) :
    (ambientFourFormTwist L).restrict (chartImmersion j) ≅ twistedAbsoluteForms chartBase 3 := by
  change (ambientAbsoluteFourForms ⊗ L).restrict (chartImmersion j) ≅ _
  exact CubicProjectiveOpenTensorSections.restrictTensorSectionIso (chartImmersion j) ambientAbsoluteFourForms L ≪≫
    (absoluteFourForms_affineModelIso j ⊗ᵢ e)

def ambientFourFormTwist_overlapComparison (L : cubicAmbientScheme.Modules)
    (e : L.restrict overlapImmersion ≅ relativeTwist overlapBase 3) :
    (ambientFourFormTwist L).restrict overlapImmersion ≅ twistedAbsoluteForms overlapBase 3 := by
  change (ambientAbsoluteFourForms ⊗ L).restrict overlapImmersion ≅ _
  exact CubicProjectiveOpenTensorSections.restrictTensorSectionIso overlapImmersion ambientAbsoluteFourForms L ≪≫
    (absoluteFourForms_puncturedModelIso ⊗ᵢ e)

theorem moduleAcyclic_of_iso {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) (n : ℕ)
    (h : Subsingleton (AffineH.Projective.H N n)) : Subsingleton (AffineH.Projective.H M n) := by
  let C := AffineH.Projective.zariskiFunctor X n
  let f := C.mapIso e
  exact ⟨fun x y => (ConcreteCategory.bijective_of_isIso f.hom).1 (@Subsingleton.elim _ h (f.hom x) (f.hom y))⟩

/-- A relative cubic pole twist on the actual ambient fourth-form sheaf
is acyclic once the affine and Laurent projective models are acyclic. -/
theorem ambientFourFormTwist_acyclic_of_models (L : cubicAmbientScheme.Modules)
    (base : ∀ j, L.restrict (chartImmersion j) ≅ relativeTwist chartBase 3)
    (intersection : L.restrict overlapImmersion ≅ relativeTwist overlapBase 3)
    (hBase : ∀ n, Subsingleton (AffineH.Projective.H (twistedAbsoluteForms chartBase 3) n))
    (hLaurent : ∀ n, Subsingleton (AffineH.Projective.H (twistedAbsoluteForms overlapBase 3) n))
    (n : ℕ) : Subsingleton (AffineH.Projective.H (ambientFourFormTwist L) n) :=
  ambientAcyclic_of_chartRestrictions (ambientFourFormTwist L)
    (fun j a => moduleAcyclic_of_iso (ambientFourFormTwist_affineComparison L j (base j)) a (hBase a))
    (fun a => moduleAcyclic_of_iso (ambientFourFormTwist_overlapComparison L intersection) a (hLaurent a)) n

#print axioms ambientAcyclic_of_chartRestrictions
#print axioms ambientFourFormTwist_acyclic_of_models

end

end MumfordUpstream.CubicAmbientFourFormCech
