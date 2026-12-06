import MumfordUpstream.CartierLogAffineRestriction
import MumfordUpstream.AlgebraicExteriorSections

/-! Changing a principal generator and scaling its numerator by the
same unit leaves the actual logarithmic section unchanged. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12000

attribute [local instance] sectionAlgebra

variable (Z : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Z.left) [QuasiCompact i]
  (q : ℕ) (U V : Z.left.affineOpens)

private abbrev R (U : Z.left.affineOpens) := sectionRing Z (op U.1)

private theorem restrictOfCoefficient (h : V.1 ≤ U.1)
    (t : R Z U) (s : R Z V) (u : (R Z V)ˣ)
    (ht : conormalIdeal Z i (op U.1) = Ideal.span {t}) (htr : IsRegular t)
    (hs : conormalIdeal Z i (op V.1) = Ideal.span {s}) (hsr : IsRegular s)
    (H : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
    (he : sectionRestriction Z (homOfLE h).op t = (u : R Z V) * s)
    (w : logNumeratorLattice (K := ℂ) q t) (v : logNumeratorLattice (K := ℂ) q s)
    (hw : sectionCoefficientExterior Z (homOfLE h).op q w.val = (u : R Z V) • v.val) :
    (cartierLogModule Z i q H).val.map (homOfLE h).op
        (cartierLogAffineSectionFromNumerator Z i q U t ht htr H w) =
      cartierLogAffineSectionFromNumerator Z i q V s hs hsr H v := by
  let f := (homOfLE h).op
  let : Algebra (R Z U) (R Z V) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R Z U) (R Z V) := IsScalarTower.of_algebraMap_eq
    (fun z => ((sectionRestriction Z f).commutes z).symm)
  have hw' := sectionCoefficientExterior_eq Z f q w.val
  change sectionCoefficientExterior Z f q w.val =
    (logNumeratorRestriction (K := ℂ) (B := R Z V) q t w).val at hw'
  exact cartierLogAffineSectionFromNumerator_restrict Z i q U V h t s u ht htr hs hsr H he w v (hw'.symm.trans hw)

omit V in
theorem cartierLogAffineSectionFromNumerator_changeGenerator
    (t s : R Z U) (u : (R Z U)ˣ)
    (ht : conormalIdeal Z i (op U.1) = Ideal.span {t}) (htr : IsRegular t)
    (hs : conormalIdeal Z i (op U.1) = Ideal.span {s}) (hsr : IsRegular s)
    (H : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
    (he : t = (u : R Z U) * s)
    (w : logNumeratorLattice (K := ℂ) q t) (v : logNumeratorLattice (K := ℂ) q s)
    (hw : w.val = (u : R Z U) • v.val) :
    cartierLogAffineSectionFromNumerator Z i q U t ht htr H w =
      cartierLogAffineSectionFromNumerator Z i q U s hs hsr H v := by
  let f : op U.1 ⟶ op U.1 := (homOfLE (le_rfl : U.1 ≤ U.1)).op
  have hf : f = 𝟙 _ := Subsingleton.elim _ _
  have ht' : sectionRestriction Z f t = t := by
    rw [hf]
    change ((sectionAlgebraFunctor Z).map (𝟙 (op U.1))).hom t = t
    exact ConcreteCategory.congr_hom ((sectionAlgebraFunctor Z).map_id (op U.1)) t
  have hw' : sectionCoefficientExterior Z f q w.val = (u : R Z U) • v.val := by
    rw [hf,sectionCoefficientExterior_id]
    exact hw
  have h := restrictOfCoefficient Z i q U U le_rfl t s u ht htr hs hsr H (ht'.trans he) w v hw'
  change (cartierLogModule Z i q H).val.map f _ = _ at h
  rw [hf,PresheafOfModules.map_id] at h
  exact h

#print axioms cartierLogAffineSectionFromNumerator_changeGenerator

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
