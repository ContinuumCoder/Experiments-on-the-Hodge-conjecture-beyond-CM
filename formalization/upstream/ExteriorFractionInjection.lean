import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
import Mathlib.RingTheory.Localization.FractionRing

/-! Exterior powers of a free module of differentials inject into the
same exterior powers over the fraction field. -/

namespace MumfordUpstream.ExteriorFractionInjection

open OAI.AlgebraicGeometry.Comparison.Betti.Exterior
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable (A L : Type) [CommRing A] [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L]
  [Algebra ℂ A] [Algebra ℂ L] [IsScalarTower ℂ A L] [Module.Free A Ω[A⁄ℂ]]

theorem exterior_fractionMap_injective (k : ℕ) :
    Function.Injective (formsMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ A L)) k) := by
  classical
  let J := Module.Free.ChooseBasisIndex A Ω[A⁄ℂ]
  let : LinearOrder J := linearOrderOfSTO WellOrderingRel
  let b := (Module.Free.chooseBasis A Ω[A⁄ℂ]).exteriorPower k
  let : Algebra.FormallyEtale A L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let f := Localization.coefficientExteriorMap ℂ A L k
  let hf : IsBaseChange L f := Localization.coefficientExteriorMap_isBaseChange ℂ A L k
  intro x y hxy
  have hm (a : Forms (CommAlgCat.of ℂ A) k) :
      f a = formsMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ A L)) k a :=
    LinearMap.congr_fun (LocalizationNaturality.coefficientExteriorMap_restrict A L k) a
  have h : f x = f y := (hm x).trans (hxy.trans (hm y).symm)
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  apply IsFractionRing.injective A L
  rw [← hf.basis_repr_comp_apply b, ← hf.basis_repr_comp_apply b, h]

#print axioms exterior_fractionMap_injective

end
end MumfordUpstream.ExteriorFractionInjection
