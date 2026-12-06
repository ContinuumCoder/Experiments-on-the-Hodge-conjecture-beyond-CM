import MumfordUpstream.ExteriorFractionInjection
import MumfordUpstream.ProjectiveRatioField

/-! Pullback of actual exterior differentials along the coordinate-ratio
field inclusion is injective. -/

namespace MumfordUpstream.ProjectiveRatioExterior

open CategoryTheory
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open MumfordUpstream.ProjectiveRatioField MumfordUpstream.ExteriorFractionInjection

noncomputable section

set_option maxHeartbeats 450000

variable (ι : Type)

theorem formsMap_ratioChart_injective (k : ℕ) :
    Function.Injective (formsMap (CommAlgCat.ofHom (ratioChart ι)) k) := by
  apply Function.LeftInverse.injective
    (g := formsMap (CommAlgCat.ofHom (sliceChart ι)) k)
  intro w
  rw [← formsMap_comp]
  have h : CommAlgCat.ofHom (ratioChart ι) ≫ CommAlgCat.ofHom (sliceChart ι) =
      𝟙 (CommAlgCat.of ℂ (RatBase ι)) := CommAlgCat.hom_ext (sliceChart_comp_ratioChart ι)
  rw [h, formsMap_id]

#print axioms formsMap_ratioChart_injective

theorem formsMap_ratioChartToField_injective (k : ℕ) :
    Function.Injective (formsMap (CommAlgCat.ofHom (ratioChartToField ι)) k) := by
  let R := RatSource ι
  let B := RatioChart ι
  let L := SourceField ι
  let c := ratioChartToField ι
  let : IsDomain B := Function.Injective.isDomain c.toRingHom (ratioChartToField_injective ι)
  let : Algebra B L := c.toRingHom.toAlgebra
  let : IsScalarTower R B L := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun x => (ratioChartToField_algebraMap ι x).symm)
  let : IsScalarTower ℂ B L := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun x => (c.commutes x).symm)
  let : IsFractionRing B L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers (chartFactor ι)) B L
  let : Module.Free R Ω[R⁄ℂ] :=
    Module.Free.of_basis (KaehlerDifferential.mvPolynomialBasis ℂ (Option ι))
  let : Algebra.FormallyEtale R B :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (chartFactor ι))
  let : Module.Free B Ω[B⁄ℂ] := (KaehlerDifferential.isBaseChange_of_formallyEtale ℂ R B).free
  exact exterior_fractionMap_injective B L k

#print axioms formsMap_ratioChartToField_injective

theorem formsMap_ratioField_injective (k : ℕ) :
    Function.Injective (formsMap (CommAlgCat.ofHom (ratioFieldMap ι)) k) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  let R := RatBase ι
  let K := RatField ι
  let L := SourceField ι
  let S := nonZeroDivisors R
  let i := CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ R K)
  let j := CommAlgCat.ofHom (ratioFieldMap ι)
  let p := CommAlgCat.ofHom (ratioChart ι)
  let q := CommAlgCat.ofHom (ratioChartToField ι)
  let : Module.Free R Ω[R⁄ℂ] :=
    Module.Free.of_basis (KaehlerDifferential.mvPolynomialBasis ℂ ι)
  let f := Localization.coefficientExteriorMap ℂ R K k
  let : IsLocalizedModule S f :=
    Localization.coefficientExteriorMap_isLocalizedModule ℂ R K S k
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalizedModule.surj S f w
  have hsa : algebraMap R K (s : R) • w = formsMap i k a :=
    (IsScalarTower.algebraMap_smul K (s : R) w).trans
      (hs.trans (LinearMap.congr_fun (LocalizationNaturality.coefficientExteriorMap_restrict R K k) a))
  have hcomp : i ≫ j = p ≫ q := CommAlgCat.hom_ext
    (AlgHom.ext fun r => ratioFieldMap_algebraMap ι r)
  have ha : formsMap q k (formsMap p k a) = 0 := by
    rw [← formsMap_comp, ← hcomp, formsMap_comp, ← hsa, formsMap_smul]
    change formsMap j k w = 0 at hw
    rw [hw, smul_zero]
  have az : a = 0 := by
    apply formsMap_ratioChart_injective ι k
    apply formsMap_ratioChartToField_injective ι k
    rw [ha]
    simp
  rw [az, map_zero] at hsa
  exact (smul_eq_zero.mp hsa).resolve_left (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2)

#print axioms formsMap_ratioField_injective

end
end MumfordUpstream.ProjectiveRatioExterior
