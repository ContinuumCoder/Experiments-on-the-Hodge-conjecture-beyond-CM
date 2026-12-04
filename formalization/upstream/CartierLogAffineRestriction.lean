import MumfordUpstream.CartierIdealDualFrameRestriction
import MumfordUpstream.CartierLogTwistedSections

/-! The canonical actual Cartier log sections agree on an affine
overlap when their native numerator fractions agree. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (Z : Over complexBase) {E : Scheme.{0}} (c : E ⟶ Z.left) [QuasiCompact c]

private abbrev R (U : Z.left.Opens) := sectionRing Z (op U)
private abbrev L (U : Z.left.Opens) := (poleLine Z c).val.obj (op U)
private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)

local instance affineOverlapComplex (U : Z.left.Opens) : Algebra ℂ (R Z U) :=
  specSectionScalarAlgebra Z.hom U

/-- The native numerator divided by its equation, as a section
of the actual Cartier logarithmic sheaf over the given affine open. -/
def cartierLogAffineSectionFromNumerator (q : ℕ) (U : Z.left.affineOpens) (t : R Z U.1)
    (hI : conormalIdeal Z c (op U.1) = Ideal.span {t}) (ht : IsRegular t)
    (h : H Z c) (w : logNumeratorLattice (K := ℂ) q t) :
    (cartierLogModule Z c q h).val.obj (op U.1) :=
  let p : L Z c U.1 := affineCartierNormalizedDual c U t hI ht
  cartierLogTwistedSection Z c q (op U.1) t hI ht h p w

omit [QuasiCompact c] in
private theorem cartierLogTwistedSection_eq_of_normalizedNumerator (q : ℕ) (V : Z.left.Opens)
    (r s : R Z V) (u : (R Z V)ˣ) (he : r = (u : R Z V) * s)
    (hI : conormalIdeal Z c (op V) = Ideal.span {r}) (hr : IsRegular r)
    (hJ : conormalIdeal Z c (op V) = Ideal.span {s}) (hs : IsRegular s) (h : H Z c)
    (p : L Z c V) (w : logNumeratorLattice (K := ℂ) q r)
    (v : logNumeratorLattice (K := ℂ) q s) (hw : w.val = (u : R Z V) • v.val) :
    cartierLogTwistedSection Z c q (op V) r hI hr h ((u⁻¹ : (R Z V)ˣ).val • p) w =
      cartierLogTwistedSection Z c q (op V) s hJ hs h p v := by
  subst r
  have ew : w = changeNumeratorEquation q s u v := Subtype.ext hw
  exact (congrArg (cartierLogTwistedSection Z c q (op V) ((u : R Z V) * s) hI hr h
    ((u⁻¹ : (R Z V)ˣ).val • p)) ew).trans
    (cartierLogTwistedSection_changeEquation Z c q (op V) s u hJ hs hI hr h p v)

/-- An equality of native fractions on the actual affine overlap
implies equality of the actual Cartier logarithmic sections. -/
theorem cartierLogAffineSectionFromNumerator_restrict (q : ℕ)
    (U V : Z.left.affineOpens) (hVU : V.1 ≤ U.1)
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
    (cartierLogModule Z c q h).val.map (homOfLE hVU).op
      (cartierLogAffineSectionFromNumerator Z c q U t hI ht h w) =
    cartierLogAffineSectionFromNumerator Z c q V s hJ hs h v := by
  let f := (homOfLE hVU).op
  let : Algebra (R Z U.1) (R Z V.1) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R Z U.1) (R Z V.1) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
  let tu := sectionRestriction Z f t
  let p : L Z c U.1 := affineCartierNormalizedDual c U t hI ht
  let p' : L Z c V.1 := affineCartierNormalizedDual c V s hJ hs
  have hT : conormalIdeal Z c (op V.1) = Ideal.span {tu} := by
    change conormalIdeal Z c (op V.1) = Ideal.span {sectionRestriction Z f t}
    rw [he, Ideal.span_singleton_mul_left_unit u.isUnit]
    exact hJ
  have htV : IsRegular tu := by
    change IsRegular (sectionRestriction Z (homOfLE hVU).op t)
    rw [he]
    exact u.isUnit.isRegular.mul hs
  have hd := affineCartierNormalizedDual_restrict c U V hVU t s u hI ht hJ hs he
  change (poleLine Z c).val.map f p = (u⁻¹ : (R Z V.1)ˣ).val • p' at hd
  change (cartierLogModule Z c q h).val.map f
    (cartierLogTwistedSection Z c q (op U.1) t hI ht h p w) =
    cartierLogTwistedSection Z c q (op V.1) s hJ hs h p' v
  rw [cartierLogTwistedSection_restrict Z c q hVU t hI ht hT htV h p w, hd]
  exact cartierLogTwistedSection_eq_of_normalizedNumerator Z c q V.1 tu s u he hT htV hJ hs h p' _ v hw

#print axioms cartierLogAffineSectionFromNumerator_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
