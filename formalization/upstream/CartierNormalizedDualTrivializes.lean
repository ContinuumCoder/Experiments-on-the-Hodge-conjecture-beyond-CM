import MumfordUpstream.CartierIdealDualFrame

/-! A normalized section in the dual of a locally trivial ideal is
itself a genuine trivialization on the over-site. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Affine.OpenPrincipalIdealModule.BundleCycles
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local instance normalizedDualRingCommutative (X : Scheme.{0}) :
    ∀ U, IsMulCommutative (X.ringCatSheaf.obj.obj U) := fun U => by
  change IsMulCommutative (X.presheaf.obj U)
  exact IsMulCommutative.of_comm mul_comm

private theorem sheafDual_isIso_of_evaluation_one {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (x : M.val.obj (op U))
    (p : M.over U ⟶ SheafOfModules.unit (X.ringCatSheaf.over U))
    (hp : Evaluation.SheafOfModules.evalSection X.ringCatSheaf M U p x = 1) : IsIso p := by
  let R := X.ringCatSheaf
  let r := Dual.SheafOfModules.dualUnitSectionsEquiv R U (e.inv ≫ p)
  let ψ := Dual.SheafOfModules.overUnitScalarEndRingHom R U
  have h : r * Evaluation.SheafOfModules.evalSection R M U e.hom x = 1 :=
    (InvertibleEvaluation.SheafOfModules.evalSection_factor R M U e p x).symm.trans hp
  let u := (isUnit_iff_exists_inv.mpr ⟨_,h⟩ : IsUnit r).unit
  let p₀ := Dual.SheafOfModules.overUnitScalarEnd R U r
  let p₁ := Dual.SheafOfModules.overUnitScalarEnd R U (u⁻¹).val
  have hu : u.val = r := (isUnit_iff_exists_inv.mpr ⟨_,h⟩ : IsUnit r).unit_spec
  have h₀₁ : p₀ ≫ p₁ = 𝟙 _ := by
    have h₀ : ψ (u⁻¹).val * ψ r = 1 := by
      rw [← hu, ← map_mul, Units.inv_mul, map_one]
    exact congrArg End.asHom h₀
  have h₁₀ : p₁ ≫ p₀ = 𝟙 _ := by
    have h₁ : ψ r * ψ (u⁻¹).val = 1 := by
      rw [← hu, ← map_mul, Units.mul_inv, map_one]
    exact congrArg End.asHom h₁
  let hP₀ : IsIso p₀ := ⟨⟨p₁,h₀₁,h₁₀⟩⟩
  have he : e.inv ≫ p = p₀ :=
    ((Dual.SheafOfModules.dualUnitSectionsEquiv R U).symm_apply_apply (e.inv ≫ p)).symm
  have he' : p = e.hom ≫ p₀ := by rw [← he, Iso.hom_inv_id_assoc]
  rw [he']
  infer_instance

/-- The normalized dual of a regular principal affine Cartier
equation actually trivializes the ideal on its over-site. -/
theorem affineCartierNormalizedDual_isIso {X E : Scheme.{0}} (c : E ⟶ X) [QuasiCompact c]
    (U : X.affineOpens) (t : Γ(X,U.1))
    (hI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t) :
    IsIso (affineCartierNormalizedDual c U t hI ht) := by
  let M := SchemeIdealModule.BundleCycles.schemeIdealModule c
  let e := Invertible.Scheme.Modules.overTrivializationOfRestrictIso M U.1
    (affineOpenPrincipalIdealModuleIso c U t hI ht)
  exact sheafDual_isIso_of_evaluation_one M U.1 e (affineOpenPrincipalIdealSection c U t hI)
    (affineCartierNormalizedDual c U t hI ht) (affineCartierNormalizedDual_evaluation c U t hI ht)

#print axioms affineCartierNormalizedDual_isIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
