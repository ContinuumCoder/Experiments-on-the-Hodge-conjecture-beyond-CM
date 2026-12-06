import MumfordUpstream.AffineAssociatedPullbackSections
import MumfordUpstream.AffineSpecModuleSections
import MumfordUpstream.AlgebraicAffineLogNumeratorLinearity
import MumfordUpstream.AlgebraicCartierLogQuasicoherent
import MumfordUpstream.CartierLogDifferentialSheaf

/-! The logarithmic sheaf on a principal affine chart is identified with
the affine Cartier module through the actual numerator of every section. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic
open MumfordUpstream.AffineQuasiCoherentSectionMaps
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000

variable {Y : Over complexBase} [Smooth Y.hom] {I : Y.left.IdealSheafData}
  (U : AffineLogDifferentialChart Y I)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι))

private abbrev A : CommRingCat.{0} := Γ(Y.left,U.U.1)
local instance chartCoordinateAlgebra : Algebra ℂ (A U) := specSectionScalarAlgebra Y.hom U.U.1
local instance chartCoordinateDifferentials : Module.Free (A U) Ω[(A U)⁄ℂ] := Module.Free.of_basis U.frame

private abbrev L (q : ℕ) := cartierLogModule Y I.subschemeι q hI
private abbrev R (q : ℕ) := (L hI q).restrict U.U.2.fromSpec
private abbrev N (q : ℕ) := affineCartierLogModule (A U) q U.t U.regular
private abbrev G (q : ℕ) := ModuleCat.of (A U) (logNumeratorLattice (K := ℂ) q U.t)

def cartierPrincipalOpenSections (q : ℕ) :
    G U q ≅ (moduleSpecΓFunctor (R := A U)).obj (R U hI q) :=
  ((U.sections hI q).trans (fromSpecModuleSectionsEquiv U.U.2 (L hI q)).symm).toModuleIso

private def affineNumeratorSections (q : ℕ) :
    G U q ≅ (moduleSpecΓFunctor (R := A U)).obj (N U q) :=
  (affineLogNumeratorModuleEquiv (A U) q U.t U.regular).toModuleIso

private theorem restrictionFromTilde (q : ℕ) : IsIso (R U hI q).fromTildeΓ := by
  let : (L hI q).IsQuasicoherent := cartierLogModule_isQuasicoherent Y I.subschemeι q hI
  exact Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _

def cartierPrincipalOpenSectionIso (q : ℕ) : R U hI q ≅ N U q := by
  let : IsIso (R U hI q).fromTildeΓ := restrictionFromTilde U hI q
  let : IsIso (N U q).fromTildeΓ := affineCartierLogModule_fromTilde_isIso (A U) q U.t U.regular
  let T := tilde.functor (A U)
  let e := cartierPrincipalOpenSections U hI q
  let f := affineNumeratorSections U q
  exact (T.mapIso e ≪≫ asIso (R U hI q).fromTildeΓ).symm ≪≫
    T.mapIso (Iso.refl _) ≪≫ (T.mapIso f ≪≫ asIso (N U q).fromTildeΓ)

theorem cartierPrincipalOpenSectionIso_top (q : ℕ)
    (w : logNumeratorLattice (K := ℂ) q U.t) :
    (moduleSpecΓFunctor (R := A U)).map (cartierPrincipalOpenSectionIso U hI q).hom
      ((cartierPrincipalOpenSections U hI q).hom w) =
        affineLogNumeratorSection (A U) q U.t U.regular w := by
  let : IsIso (R U hI q).fromTildeΓ := restrictionFromTilde U hI q
  let : IsIso (N U q).fromTildeΓ := affineCartierLogModule_fromTilde_isIso (A U) q U.t U.regular
  have h := affineAssociatedIso_section (A := A U) (X := R U hI q) (Y := N U q)
    (cartierPrincipalOpenSections U hI q) (affineNumeratorSections U q) (Iso.refl (G U q)) w
  exact h

#print axioms cartierPrincipalOpenSectionIso_top

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
