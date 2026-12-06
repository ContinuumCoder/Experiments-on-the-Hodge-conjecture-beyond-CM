import MumfordUpstream.NormalChartLogarithmicPositiveBoundary
import OAI.AlgebraicTopology.Cohomology.Singular.Contractible

/-! The residue is determined by the ordinary relative germ. The
normalization uses the literal rational-to-complex cochain map. -/

namespace MumfordUpstream.ComplexNormalChartCohomology

open CategoryTheory TopologicalSpace Opposite Set
open MumfordUpstream.LogarithmicMeridian
open MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.CubicDivisorLocalOrientation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev κ : ℂ := 2 * (Real.pi : ℂ) * Complex.I

variable {M N E : Type} [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → N} {x : M} (P : ImmersionNormalPair E ℂ f x)

private abbrev V := TopCat.of P.relativeComplement
private abbrev L := relativeCohomologyPresheaf C (TopCat.of N) (Set.range f)ᶜ 2
private abbrev g := (L (f := f)).germ P.openNeighborhood (f x) P.point_mem_neighborhood

/-- On the actual normal complement the ordinary connecting map into
the degree-two relative stalk is an isomorphism. -/
def normalChartOrdinaryConnectingGermIso :
    Basic.singularCohomology C (V P) 1 ≅ (L (f := f)).stalk (f x) := by
  let : ContractibleSpace (Metric.ball (0 : E) P.radius) := Metric.contractibleSpace_ball P.radius_pos
  let : ContractibleSpace (Metric.ball (0 : ℂ) P.radius) := Metric.contractibleSpace_ball P.radius_pos
  let : ContractibleSpace P.neighborhood := P.homeomorph.contractibleSpace_iff.mpr inferInstance
  let h₁ := Contractible.isZero_singularCohomology_of_contractible C
    (TopCat.of P.neighborhood) 1 (by norm_num)
  let h₂ := Contractible.isZero_singularCohomology_of_contractible C
    (TopCat.of P.neighborhood) 2 (by norm_num)
  exact relativeCohomologyConnectingIso C (TopCat.of P.neighborhood) P.relativeComplement 1 h₁ h₂ ≪≫
    (@asIso _ _ _ _ (g P) (normalChartComplexRelativeGerm_isIso P 2))

theorem normalChartOrdinaryConnectingGermIso_apply (a : Basic.singularCohomology C (V P) 1) :
    (normalChartOrdinaryConnectingGermIso P).hom a =
      g P (relativeCohomologyConnecting C (TopCat.of P.neighborhood) P.relativeComplement 1 a) :=
  rfl

theorem normalChartOrdinaryConnectingGerm_injective :
    Function.Injective (fun a : Basic.singularCohomology C (V P) 1 =>
      g P (relativeCohomologyConnecting C (TopCat.of P.neighborhood) P.relativeComplement 1 a)) :=
  fun _ _ h => (normalChartOrdinaryConnectingGermIso P).toLinearEquiv.injective h

/-- One can compare a local class with a global relative class using
their actual germs. The residue criterion retains the meridian factor. -/
theorem normalChartLogarithmicResidue_iff (θ : L.obj (op ⊤))
    (hθ : L.germ ⊤ (f x) (by trivial) θ =
      g P (P.normalCohomologyMap C 2
        (rationalToComplexRelativeCohomology (TopCat.of ℂ) ({0}ᶜ : Set ℂ) 2 normalLineOrientation)))
    (a : Basic.singularCohomology C (V P) 1) (b : ℂ) :
    g P (relativeCohomologyConnecting C (TopCat.of P.neighborhood) P.relativeComplement 1 a) =
      (logarithmicPositiveOrientationFactor * b) • L.germ ⊤ (f x) (by trivial) θ ↔
    a = normalChartComplexMeridianIso P (κ * b) := by
  have H := normalChartLogarithmicResidue_positiveBoundary_germ P b
  rw [hθ]
  constructor
  · intro h
    exact normalChartOrdinaryConnectingGerm_injective P (h.trans H.symm)
  · rintro rfl
    exact H

theorem normalChartPositiveComplexNormalGerm_ne_zero :
    g P (P.normalCohomologyMap C 2
        (rationalToComplexRelativeCohomology (TopCat.of ℂ) ({0}ᶜ : Set ℂ) 2 normalLineOrientation)) ≠ 0 := by
  intro h
  have H := normalChartLogarithmicResidue_positiveBoundary_germ P 1
  let e := normalChartOrdinaryConnectingGermIso P
  have H₀ : e.hom (normalChartComplexMeridianIso P (κ * 1)) = e.hom 0 := by
    rw [e.hom.hom.map_zero,normalChartOrdinaryConnectingGermIso_apply]
    exact H.trans (by rw [h,smul_zero])
  have H₁ : κ * 1 = 0 := (normalChartComplexMeridianIso P).injective
    ((e.toLinearEquiv.injective H₀).trans (map_zero (normalChartComplexMeridianIso P)).symm)
  have hκ : κ ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  exact hκ (by simpa only [mul_one] using H₁)

#print axioms normalChartOrdinaryConnectingGermIso_apply
#print axioms normalChartOrdinaryConnectingGerm_injective
#print axioms normalChartLogarithmicResidue_iff
#print axioms normalChartPositiveComplexNormalGerm_ne_zero

end
end MumfordUpstream.ComplexNormalChartCohomology
