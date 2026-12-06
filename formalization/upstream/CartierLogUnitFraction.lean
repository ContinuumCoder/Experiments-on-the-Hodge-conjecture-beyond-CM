import MumfordUpstream.CartierLogAffineFraction
import MumfordUpstream.AlgebraicExteriorSections

/-! A Cartier logarithmic numerator with an invertible denominator
is the ordinary exterior section represented by its fraction. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000
set_option maxRecDepth 11000

attribute [local instance] sectionAlgebra

variable (Z : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Z.left) [QuasiCompact i]
  (q : ℕ) (U : Z.left.affineOpens)

private abbrev R := sectionRing Z (op U.1)

private theorem localFraction_coefficient (V : Z.left.affineOpens) (hU : V.1 ≤ U.1)
    (t : R Z U) (ht : IsRegular t)
    (hT : conormalIdeal Z i (op U.1) = Ideal.span {t})
    (hV : conormalIdeal Z i (op V.1) = ⊤)
    (u : (R Z V)ˣ) (hu : sectionRestriction Z (homOfLE hU).op t = u)
    (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
    (w : logNumeratorLattice (K := ℂ) q t) :
    (cartierLogModule Z i q hI).val.map (homOfLE hU).op
      (cartierLogAffineSectionFromNumerator Z i q U t hT ht hI w) =
    (regularToCartierLogModule Z i q hI).val.app (op V.1)
      (nativeExteriorSection Z q V.1 (((u⁻¹ : (R Z V)ˣ) : R Z V) •
        sectionCoefficientExterior Z (homOfLE hU).op q w.val)) := by
  let f := (homOfLE hU).op
  let : Algebra (R Z U) (R Z V) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R Z U) (R Z V) := IsScalarTower.of_algebraMap_eq
    (fun z => ((sectionRestriction Z f).commutes z).symm)
  have H := cartierLogAffineSectionFromNumerator_fraction Z i q U V hU t ht hT hV u hu hI w
  have hw := sectionCoefficientExterior_eq Z f q w.val
  change sectionCoefficientExterior Z f q w.val =
    (logNumeratorRestriction (K := ℂ) (B := R Z V) q t w).val at hw
  rw [hw]
  exact H

theorem cartierLogAffineSectionFromNumerator_unit
    (u : (R Z U)ˣ)
    (hT : conormalIdeal Z i (op U.1) = Ideal.span {(u : R Z U)})
    (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
    (w : logNumeratorLattice (K := ℂ) q (u : R Z U)) :
    cartierLogAffineSectionFromNumerator Z i q U u hT u.isUnit.isRegular hI w =
      (regularToCartierLogModule Z i q hI).val.app (op U.1)
        (nativeExteriorSection Z q U.1 (((u⁻¹ : (R Z U)ˣ) : R Z U) • w.val)) := by
  let f : op U.1 ⟶ op U.1 := (homOfLE (le_rfl : U.1 ≤ U.1)).op
  have hf : f = 𝟙 _ := Subsingleton.elim _ _
  have hu : sectionRestriction Z f (u : R Z U) = u := by
    rw [hf]
    change ((sectionAlgebraFunctor Z).map (𝟙 (op U.1))).hom (u : R Z U) = (u : R Z U)
    exact ConcreteCategory.congr_hom ((sectionAlgebraFunctor Z).map_id (op U.1)) (u : R Z U)
  have hV : conormalIdeal Z i (op U.1) = ⊤ := hT.trans (Ideal.span_singleton_eq_top.mpr u.isUnit)
  have H := localFraction_coefficient Z i q U U le_rfl (u : R Z U)
    u.isUnit.isRegular hT hV u hu hI w
  change (cartierLogModule Z i q hI).val.map f
      (cartierLogAffineSectionFromNumerator Z i q U u hT u.isUnit.isRegular hI w) =
    (regularToCartierLogModule Z i q hI).val.app (op U.1)
      (nativeExteriorSection Z q U.1 (((u⁻¹ : (R Z U)ˣ) : R Z U) • sectionCoefficientExterior Z f q w.val)) at H
  rw [hf,PresheafOfModules.map_id,sectionCoefficientExterior_id] at H
  exact H

theorem cartierLogAffineSectionFromNumerator_unit_of_eq
    (t : R Z U) (u : (R Z U)ˣ) (hu : t = u)
    (hT : conormalIdeal Z i (op U.1) = Ideal.span {t}) (ht : IsRegular t)
    (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
    (w : logNumeratorLattice (K := ℂ) q t) :
    cartierLogAffineSectionFromNumerator Z i q U t hT ht hI w =
      (regularToCartierLogModule Z i q hI).val.app (op U.1)
        (nativeExteriorSection Z q U.1 (((u⁻¹ : (R Z U)ˣ) : R Z U) • w.val)) := by
  subst t
  exact cartierLogAffineSectionFromNumerator_unit Z i q U u hT hI w

#print axioms cartierLogAffineSectionFromNumerator_unit

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
