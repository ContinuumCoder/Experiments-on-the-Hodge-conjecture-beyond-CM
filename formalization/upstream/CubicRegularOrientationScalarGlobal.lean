import MumfordUpstream.CubicRegularOrientationScalar
import MumfordUpstream.CubicIntrinsicIHRelativeDeck
import MumfordUpstream.DerivedHomologicalFunctor

/-! The rational regular orientation scalar also relates the global
ordinary relative classes of the fixed cubic. -/

namespace MumfordUpstream.CubicOrientedDeligneComparison

open CategoryTheory TopologicalSpace
open CubicAmbientTopology CubicProjectiveTopology CubicIntrinsicIHRelativeDeck
open CubicIntrinsicShiftedImageDeck CubicNormalizedIntrinsicDeck CubicSupportDeligneComparison
open CubicGeometricSupportBetti
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

private abbrev Ab := AddCommGrpCat.{0}
private abbrev X : TopCat.{0} := ambientTop
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev Q := ModuleCat.of ℚ ℚ
local instance scalarGlobalSheafDerived : HasDerivedCategory (X.Sheaf Ab) := HasDerivedCategory.standard _
local instance scalarGlobalAddDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance scalarGlobalSectionsAdditive : Γ.Additive := ⟨by intros; rfl⟩

private abbrev G := Γ.rightDerivedFunctorPlus
private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 6
private abbrev B := G ⋙ H
private abbrev t := DerivedCategory.Plus.TStructure.t (C := X.Sheaf Ab)
private abbrev K := compactCubicAdditiveSupportModel
private abbrev j := (t.truncLEι 5).app K
private abbrev β := compactRelativeBettiToDerivedSupportIso 6
private abbrev N := relativeSingularCohomology Q X (ambientComplement : Set X) 6
private abbrev d := compactShiftedAdditiveImageH6Iso
private abbrev r := compactNormalizedIntrinsicSupportIso.inv ≫ j
private abbrev W := (t.truncLE 5).obj K

local instance : B.IsHomological := DerivedHomologicalFunctor.rightDerivedHomology_isHomological Γ 6

private abbrev readout (z : B.obj K) : N := β.inv z

/-- The relative Betti class through the oriented shifted comparison. -/
def compactComparedRelative (e : W ≅ compactShiftedAdditiveImage) : compactWitnessIH4 →ₗ[ℚ]
    relativeSingularCohomology Q X (ambientComplement : Set X) 6 :=
  AddMonoidHom.toRatLinearMap (show compactWitnessIH4 →+
    relativeSingularCohomology Q X (ambientComplement : Set X) 6 from (d.inv ≫ B.map (e.inv ≫ j) ≫ β.inv).hom)

theorem compactComparedRelative_scalar (e : W ≅ compactShiftedAdditiveImage) :
    ∃ q : ℚ, q ≠ 0 ∧ ∀ x : compactWitnessIH4,
      compactComparedRelative e x = q • (compactIntrinsicIH4RelativeGermKernelEquiv x).val := by
  let s := e.inv ≫ j
  obtain ⟨q,hq,h⟩ := regularOrientationScalar e compactNormalizedIntrinsicSupportIso
  refine ⟨q,hq,?_⟩
  intro x
  have hB : (q.den : ℤ) • B.map s = q.num • B.map r := by
    simpa only [Functor.map_zsmul] using congrArg B.map h
  have hv := ConcreteCategory.congr_hom hB (d.inv x)
  change (q.den : ℤ) • B.map s (d.inv x) = q.num • B.map r (d.inv x) at hv
  have hx := congrArg β.inv.hom hv
  rw [map_zsmul,map_zsmul] at hx
  rw [compactIntrinsicIH4RelativeGermKernelEquiv_apply_val]
  change readout (B.map s (d.inv x)) = q • readout (B.map r (d.inv x))
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hqd : (q.den : ℚ) * q = (q.num : ℚ) := by
    simpa only [mul_comm] using ((div_eq_iff hd).mp (Rat.num_div_den q)).symm
  apply smul_right_injective _ hd
  change (q.den : ℚ) • readout (B.map s (d.inv x)) = (q.den : ℚ) • (q • readout (B.map r (d.inv x)))
  rw [smul_smul,hqd]
  change (q.den : ℤ) • readout (B.map s (d.inv x)) = q.num • readout (B.map r (d.inv x)) at hx
  rw [← Int.cast_smul_eq_zsmul ℚ,← Int.cast_smul_eq_zsmul ℚ,Int.cast_natCast] at hx
  exact hx

#print axioms compactComparedRelative_scalar

end
end MumfordUpstream.CubicOrientedDeligneComparison
