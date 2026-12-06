import MumfordUpstream.CartierRelaxedPoleSections
import MumfordUpstream.CartierIdealDualFrameRestriction

/-! Both relaxed pole coefficients restrict using the inverse of
the strict-equation unit in the same affine frames. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local instance relaxedOverlapMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable {Z : Over complexBase} {E G : Z.left.IdealSheafData}

attribute [local instance] sectionAlgebra

private abbrev H (I : Z.left.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev L (I : Z.left.IdealSheafData) (hI : H I) (q : ℕ) := cartierLogModule Z I.subschemeι q hI
private abbrev P (I : Z.left.IdealSheafData) := poleLine Z I.subschemeι
private abbrev R (U : AdditionalDivisorChart Z E G) := sectionRing Z (op U.U.1)

variable (U V : AdditionalDivisorChart Z E G) (hVU : V.U.1 ≤ U.U.1)
  (a e : (R V)ˣ) (ha : sectionRestriction Z (homOfLE hVU).op U.g = (a : R V)*V.g)
  (he : sectionRestriction Z (homOfLE hVU).op U.t = (e : R V)*V.t)
  (hE : H E) (q : ℕ)
  (w : logNumeratorLattice (K := ℂ) q U.t) (v : logNumeratorLattice (K := ℂ) q V.t)

include ha in
theorem AdditionalDivisorChart.strictPoleFrame_restrict :
    (P G).val.map (homOfLE hVU).op U.strictPoleFrame =
      (a⁻¹ : (R V)ˣ).val • V.strictPoleFrame := by
  exact affineCartierNormalizedDual_restrict G.subschemeι U.U V.U hVU U.g V.g a
    U.strictIdeal_kernel U.g_regular V.strictIdeal_kernel V.g_regular ha

include ha he in
/-- The normalized simple-pole sections agree when the numerators
differ by one strict and one exceptional transition unit. -/
theorem AdditionalDivisorChart.relaxedSimpleSections_restrict
    (hw : letI : Algebra (R U) (R V) := (sectionRestriction Z (homOfLE hVU).op).toRingHom.toAlgebra
      letI : IsScalarTower ℂ (R U) (R V) :=
        IsScalarTower.of_algebraMap_eq (fun z => ((sectionRestriction Z (homOfLE hVU).op).commutes z).symm)
      coefficientExteriorMap ℂ (R U) (R V) q w.val = (e : R V) • ((a : R V) • v.val)) :
    (L E hE q ⊗ P G).val.map (homOfLE hVU).op (U.relaxedSimpleSections hE q w) =
      V.relaxedSimpleSections hE q v := by
  let f := (homOfLE hVU).op
  let M := L E hE q
  let N := P G
  let z := V.base.sections hE q v
  have hLog : M.val.map f (U.base.sections hE q w) = (a : R V) • z :=
    (cartierLogAffineSectionFromNumerator_restrict Z E.subschemeι q U.U V.U hVU U.t V.t e
      U.base.conormal_principal U.t_regular V.base.conormal_principal V.t_regular hE he w ((a : R V) • v) hw).trans
      ((V.base.sections hE q).map_smul (a : R V) v)
  change (M ⊗ N).val.map f
      (TensorSections.tensorSection M N U.U.1 (U.base.sections hE q w) U.strictPoleFrame) =
    TensorSections.tensorSection M N V.U.1 z V.strictPoleFrame
  rw [TensorSections.tensorSection_restrict M N hVU, hLog,
    AdditionalDivisorChart.strictPoleFrame_restrict U V hVU a ha]
  rw [TensorSectionBilinear.tensorSection_smul_both, Units.mul_inv, one_smul]

include ha he in
/-- The normalized double-pole sections agree when the numerators
differ by the square of the strict transition unit and one exceptional unit. -/
theorem AdditionalDivisorChart.relaxedDoubleSections_restrict
    (hw : letI : Algebra (R U) (R V) := (sectionRestriction Z (homOfLE hVU).op).toRingHom.toAlgebra
      letI : IsScalarTower ℂ (R U) (R V) :=
        IsScalarTower.of_algebraMap_eq (fun z => ((sectionRestriction Z (homOfLE hVU).op).commutes z).symm)
      coefficientExteriorMap ℂ (R U) (R V) q w.val = (e : R V) • ((a : R V)^2 • v.val)) :
    (L E hE q ⊗ (P G ⊗ P G)).val.map (homOfLE hVU).op (U.relaxedDoubleSections hE q w) =
      V.relaxedDoubleSections hE q v := by
  let f := (homOfLE hVU).op
  let M := L E hE q
  let N := P G
  let z := V.base.sections hE q v
  have hLog : M.val.map f (U.base.sections hE q w) = (a : R V)^2 • z :=
    (cartierLogAffineSectionFromNumerator_restrict Z E.subschemeι q U.U V.U hVU U.t V.t e
      U.base.conormal_principal U.t_regular V.base.conormal_principal V.t_regular hE he w ((a : R V)^2 • v) hw).trans
      ((V.base.sections hE q).map_smul ((a : R V)^2) v)
  change (M ⊗ (N ⊗ N)).val.map f
      (TensorSections.tensorSection M (N ⊗ N) U.U.1 (U.base.sections hE q w)
        (TensorSections.tensorSection N N U.U.1 U.strictPoleFrame U.strictPoleFrame)) =
    TensorSections.tensorSection M (N ⊗ N) V.U.1 z
      (TensorSections.tensorSection N N V.U.1 V.strictPoleFrame V.strictPoleFrame)
  rw [TensorSections.tensorSection_restrict M (N ⊗ N) hVU, TensorSections.tensorSection_restrict N N hVU, hLog,
    AdditionalDivisorChart.strictPoleFrame_restrict U V hVU a ha]
  rw [TensorSectionBilinear.tensorSection_smul_both N N, TensorSectionBilinear.tensorSection_smul_both M (N ⊗ N)]
  have hUnit : (a : R V)^2 * ((↑a⁻¹ : R V) * (↑a⁻¹ : R V)) = 1 := by
    rw [← pow_two, ← mul_pow, Units.mul_inv, one_pow]
  rw [hUnit, one_smul]

#print axioms AdditionalDivisorChart.relaxedSimpleSections_restrict
#print axioms AdditionalDivisorChart.relaxedDoubleSections_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
