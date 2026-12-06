import MumfordUpstream.AlgebraicCartierRegularLogInclusion
import MumfordUpstream.CartierLogAffineRestriction

/-! On each actual affine piece of the complement, the intrinsic Cartier
inclusion identifies the logarithmic section with its literal fraction. -/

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
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

variable (Z : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Z.left) [QuasiCompact i]

private abbrev R (U : Z.left.Opens) := sectionRing Z (op U)
private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i)

local instance complementChartScalar (U : Z.left.Opens) : Algebra ℂ (R Z U) :=
  specSectionScalarAlgebra Z.hom U

/-- After restriction to a principal chart avoiding the divisor, the
ordinary form assigned to an actual logarithmic numerator is its
localization divided by the same localized equation. -/
theorem cartierLogAffineSectionFromNumerator_fraction (q : ℕ)
    (U V : Z.left.affineOpens) (hVU : V.1 ≤ U.1)
    (t : R Z U.1) (ht : IsRegular t)
    (hT : conormalIdeal Z i (op U.1) = Ideal.span {t})
    (hV : conormalIdeal Z i (op V.1) = ⊤)
    (u : (R Z V.1)ˣ) (hu : sectionRestriction Z (homOfLE hVU).op t = u)
    (hI : H Z i) (w : logNumeratorLattice (K := ℂ) q t) :
    let f := (homOfLE hVU).op
    letI : Algebra (R Z U.1) (R Z V.1) := (sectionRestriction Z f).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (R Z U.1) (R Z V.1) :=
      IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
    let F := exteriorModulePresheaf Z q
    let a : exteriorForms Z q (op V.1) := ((u⁻¹ : (R Z V.1)ˣ) : R Z V.1) •
      (logNumeratorRestriction (K := ℂ) (B := R Z V.1) q t w).val
    (cartierLogModule Z i q hI).val.map f (cartierLogAffineSectionFromNumerator Z i q U t hT ht hI w) =
    (regularToCartierLogModule Z i q hI).val.app (op V.1)
      (((PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)).unit.app F).app (op V.1) a) := by
  dsimp only
  let f := (homOfLE hVU).op
  let : Algebra (R Z U.1) (R Z V.1) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R Z U.1) (R Z V.1) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
  let v := logNumeratorRestriction (K := ℂ) (B := R Z V.1) q t w
  let a : exteriorForms Z q (op V.1) := ((u⁻¹ : (R Z V.1)ˣ) : R Z V.1) • v.val
  have h1 : conormalIdeal Z i (op V.1) = Ideal.span {(1 : R Z V.1)} := hV.trans Ideal.span_singleton_one.symm
  have hU : sectionRestriction Z f t = (u : R Z V.1) * 1 := hu.trans (mul_one _).symm
  let v₀ := regularLogNumerator q (1 : R Z V.1) a
  have hi : v.val = (u : R Z V.1) • v₀.val := by
    change v.val = (u : R Z V.1) • ((1 : R Z V.1) • a)
    rw [one_smul]
    change v.val = (u : R Z V.1) • ((↑u⁻¹ : R Z V.1) • v.val)
    rw [smul_smul,Units.mul_inv,one_smul]
  exact (cartierLogAffineSectionFromNumerator_restrict Z i q U V hVU t 1 u hT ht h1
    isRegular_one hI hU w v₀ hi).trans
    (regularToCartierLogModule_affineNumerator Z i q V 1 h1 isRegular_one hI a).symm

#print axioms cartierLogAffineSectionFromNumerator_fraction

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
