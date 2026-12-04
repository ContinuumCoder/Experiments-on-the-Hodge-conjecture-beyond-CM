import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality

/-! Exterior differentials of a free module of Kähler differentials
inject after an injective formally étale scalar extension. -/

namespace MumfordUpstream.ExteriorEtaleInjection

open OAI.AlgebraicGeometry.Comparison.Betti.Exterior
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
  [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B] [Module.Free A Ω[A⁄ℂ]]
  [Algebra.FormallyEtale A B]

theorem exterior_etaleMap_injective (hinj : Function.Injective (algebraMap A B)) (q : ℕ) :
    Function.Injective (formsMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ A B)) q) := by
  classical
  let J := Module.Free.ChooseBasisIndex A Ω[A⁄ℂ]
  let : LinearOrder J := linearOrderOfSTO WellOrderingRel
  let b := (Module.Free.chooseBasis A Ω[A⁄ℂ]).exteriorPower q
  let f := Localization.coefficientExteriorMap ℂ A B q
  let hf : IsBaseChange B f := Localization.coefficientExteriorMap_isBaseChange ℂ A B q
  intro x y hxy
  have hm (a : Forms (CommAlgCat.of ℂ A) q) :
      f a = formsMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ A B)) q a :=
    LinearMap.congr_fun (LocalizationNaturality.coefficientExteriorMap_restrict A B q) a
  have h : f x = f y := (hm x).trans (hxy.trans (hm y).symm)
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  apply hinj
  rw [← hf.basis_repr_comp_apply b, ← hf.basis_repr_comp_apply b, h]

#print axioms exterior_etaleMap_injective

end
end MumfordUpstream.ExteriorEtaleInjection
