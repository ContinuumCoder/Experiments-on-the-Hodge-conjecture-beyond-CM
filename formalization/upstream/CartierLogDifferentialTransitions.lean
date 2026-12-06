import Mumford.CubicLogDifferentialRestriction
import MumfordUpstream.CartierLogSectionLinearity

/-! The exterior derivative of a Cartier logarithmic section agrees
on affine overlaps in the actual logarithmic module. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {B κ : Type} [CommRing B] [Algebra ℂ B] [Fintype κ] [LinearOrder κ]

theorem nativeLogDifferential_of_unitEquation (b : Basis κ B Ω[B⁄ℂ]) (q : ℕ)
    {r s : B} (u : Bˣ) (he : r = (u : B) * s) (hr : IsRegular r) (hs : IsRegular s)
    (w : logNumeratorLattice (K := ℂ) q r) (v : logNumeratorLattice (K := ℂ) q s)
    (hw : w.val = (u : B) • v.val) :
    (nativeLogDifferential b q r hr w).val = (u : B) • (nativeLogDifferential b q s hs v).val := by
  subst r
  have hv : w = changeNumeratorEquation q s u v := Subtype.ext hw
  rw [hv, nativeLogDifferential_changeEquation]
  rfl

end
end Mumford.Cubic

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential Module
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (Z : Over complexBase) {E : Scheme.{0}} (c : E ⟶ Z.left) [QuasiCompact c]

private abbrev R (U : Z.left.Opens) := sectionRing Z (op U)
private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)

local instance affineDifferentialSectionComplex (U : Z.left.Opens) : Algebra ℂ (R Z U) :=
  specSectionScalarAlgebra Z.hom U

theorem cartierLogAffineSection_d_restrict (q : ℕ)
    (U V : Z.left.affineOpens) (hVU : V.1 ≤ U.1)
    {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    (b : Basis ι (R Z U.1) Ω[R Z U.1⁄ℂ]) (b' : Basis κ (R Z V.1) Ω[R Z V.1⁄ℂ])
    (t : R Z U.1) (s : R Z V.1) (u : (R Z V.1)ˣ)
    (hI : conormalIdeal Z c (op U.1) = Ideal.span {t}) (ht : IsRegular t)
    (hJ : conormalIdeal Z c (op V.1) = Ideal.span {s}) (hs : IsRegular s) (h : H Z c)
    (he : sectionRestriction Z (homOfLE hVU).op t = (u : R Z V.1) * s)
    (w : logNumeratorLattice (K := ℂ) q t) (v : logNumeratorLattice (K := ℂ) q s)
    (hw : letI : Algebra (R Z U.1) (R Z V.1) :=
      (sectionRestriction Z (homOfLE hVU).op).toRingHom.toAlgebra
      letI : IsScalarTower ℂ (R Z U.1) (R Z V.1) :=
        IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z (homOfLE hVU).op).commutes x).symm)
      (logNumeratorRestriction (K := ℂ) (B := R Z V.1) q t w).val = (u : R Z V.1) • v.val) :
    (cartierLogModule Z c (q+1) h).val.map (homOfLE hVU).op
      (cartierLogAffineSectionFromNumerator Z c (q+1) U t hI ht h (nativeLogDifferential b q t ht w)) =
    cartierLogAffineSectionFromNumerator Z c (q+1) V s hJ hs h (nativeLogDifferential b' q s hs v) := by
  let f := (homOfLE hVU).op
  let : Algebra (R Z U.1) (R Z V.1) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R Z U.1) (R Z V.1) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
  let r := algebraMap (R Z U.1) (R Z V.1) t
  have hr : IsRegular r := by
    change IsRegular (sectionRestriction Z f t)
    rw [he]
    exact u.isUnit.isRegular.mul hs
  apply cartierLogAffineSectionFromNumerator_restrict Z c (q+1) U V hVU t s u hI ht hJ hs h he
  change (logNumeratorRestriction (K := ℂ) (B := R Z V.1) (q+1) t
    (nativeLogDifferential b q t ht w)).val = _
  rw [← nativeLogDifferential_restrict b b' q t ht hr w]
  exact nativeLogDifferential_of_unitEquation b' q u he hr hs _ v hw

#print axioms cartierLogAffineSection_d_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
