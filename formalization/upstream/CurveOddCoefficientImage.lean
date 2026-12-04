import Mumford.OddHodgeQuotientLift
import MumfordUpstream.CurveMarkedOpenLeray
import Mathlib.Topology.Sheaves.Skyscraper

/-! Compare the image of the doubled odd restriction with the
normalized odd quotient used to choose the surface basis. -/

namespace MumfordUpstream.CurveOddCoefficientImage

open CategoryTheory Limits TopologicalSpace TopCat.Presheaf
open Mumford Mumford.DeligneIntersectionComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Mod := ModuleCat.{0} ℚ

variable {A O L : Mod} (σ : Module.End ℚ A) (r : A →ₗ[ℚ] O)
  (Q : A →ₗ[ℚ] L) (j : L →ₗ[ℚ] O)
  (hQ : Function.Surjective Q) (hj : Function.Injective j)
  (h : ∀ a, j (Q a) = r (a - σ a))

include Q hQ h in
private theorem scaledImage :
    ((2 : ℚ)⁻¹ • j).range = (r.comp (rationalOddPart σ)).range := by
  ext x
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := hQ b
    exact ⟨a,by simp only [LinearMap.smul_apply, LinearMap.comp_apply, rationalOddPart,
      LinearMap.sub_apply, LinearMap.id_coe, id_eq, map_smul,h]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨Q a,by simp only [LinearMap.smul_apply, LinearMap.comp_apply, rationalOddPart,
      LinearMap.sub_apply, LinearMap.id_coe, id_eq, map_smul,h]⟩

include Q hQ hj h in
/-- The quotient of an actual image factorization is canonically the
ordinary odd restriction image, with its factor of two removed. -/
def normalizedOddImageEquiv : L ≃ₗ[ℚ] (r.comp (rationalOddPart σ)).range := by
  let k : L →ₗ[ℚ] O := (2 : ℚ)⁻¹ • j
  have hk : Function.Injective k := by
    intro x y hxy
    apply hj
    have hxy' := congrArg ((2 : ℚ) • ·) hxy
    simpa only [k,LinearMap.smul_apply,smul_smul,mul_inv_cancel₀ (by norm_num : (2 : ℚ) ≠ 0),
      one_smul] using hxy'
  exact (LinearEquiv.ofInjective k hk).trans (LinearEquiv.ofEq _ _ (scaledImage σ r Q j hQ h))

theorem normalizedOddImageEquiv_quotient (a : A) :
    normalizedOddImageEquiv σ r Q j hQ hj h (Q a) = oddRestrictionQuotient σ r a := by
  apply Subtype.ext
  change (2 : ℚ)⁻¹ • j (Q a) = r ((2 : ℚ)⁻¹ • (a - σ a))
  rw [h,map_smul]

#print axioms normalizedOddImageEquiv_quotient

section Stalk

private abbrev ST {S : TopCat.{0}} (s : S) := TopCat.Sheaf.forget Mod S ⋙ stalkFunctor Mod s

private theorem stalkPreservesFiniteLimits {S : TopCat.{0}} (s : S) :
    PreservesFiniteLimits (ST s) := by
  let F : ((Opens S)ᵒᵖ ⥤ Mod) ⥤ ((OpenNhds s)ᵒᵖ ⥤ Mod) :=
    (Functor.whiskeringLeft _ _ _).obj (OpenNhds.inclusion s).op
  have hColim : PreservesFilteredColimitsOfSize.{0,0} (forget Mod) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0} _
  letI : PreservesFiniteLimits (stalkFunctor Mod s) :=
    comp_preservesFiniteLimits F (colim : ((OpenNhds s)ᵒᵖ ⥤ Mod) ⥤ _)
  exact comp_preservesFiniteLimits (TopCat.Sheaf.forget Mod S) (stalkFunctor Mod s)

variable {S : TopCat.{0}} (s : S) {M N : RationalSheaves S} (f : M ⟶ N)
  {H V : Mod} (e₀ : (ST s).obj M ≃ₗ[ℚ] H) (e₁ : (ST s).obj N ≃ₗ[ℚ] V)
  (d : Module.End ℚ H) (a : H →ₗ[ℚ] V)
  (hSquare : ∀ x, e₁ (((ST s).map f) x) = a (e₀ x - d (e₀ x)))

private abbrev quotient := ((ST s).map (factorThruImage f)).hom
private abbrev includeImage := ((ST s).map (image.ι f)).hom

private theorem quotient_surjective : Function.Surjective (quotient s f) := by
  classical
  let : (ST s).IsLeftAdjoint := (stalkSkyscraperSheafAdjunction (C := Mod) s).isLeftAdjoint
  exact (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi ((ST s).map (factorThruImage f)))

private theorem includeImage_injective : Function.Injective (includeImage s f) := by
  let : PreservesFiniteLimits (ST s) := stalkPreservesFiniteLimits s
  exact (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono ((ST s).map (image.ι f)))

private theorem imageFactor_apply (x : (ST s).obj M) :
    includeImage s f (quotient s f x) = (ST s).map f x := by
  have hf := congrArg (ST s).map (image.fac f)
  rw [Functor.map_comp] at hf
  exact ConcreteCategory.congr_hom hf x

include hSquare in
private theorem imageFactor_normalized (x : H) :
    (e₁.toLinearMap.comp (includeImage s f)) ((quotient s f).comp e₀.symm.toLinearMap x) =
      a (x - d x) := by
  change e₁ (includeImage s f (quotient s f (e₀.symm x))) = _
  rw [imageFactor_apply,hSquare,e₀.apply_symm_apply]

include hSquare in
/-- A normalized fibre comparison identifies the actual stalk of the
image sheaf with the odd Betti restriction quotient. -/
def nativeOddImageStalkEquiv :
    (ST s).obj (image f) ≃ₗ[ℚ] (a.comp (rationalOddPart d)).range :=
  normalizedOddImageEquiv d a ((quotient s f).comp e₀.symm.toLinearMap)
    (e₁.toLinearMap.comp (includeImage s f))
    ((quotient_surjective s f).comp e₀.symm.surjective)
    (e₁.injective.comp (includeImage_injective s f))
    (imageFactor_normalized s f e₀ e₁ d a hSquare)

theorem nativeOddImageStalkEquiv_factorThruImage (x : (ST s).obj M) :
    nativeOddImageStalkEquiv s f e₀ e₁ d a hSquare (quotient s f x) = oddRestrictionQuotient d a (e₀ x) := by
  have hx := normalizedOddImageEquiv_quotient d a ((quotient s f).comp e₀.symm.toLinearMap)
    (e₁.toLinearMap.comp (includeImage s f))
    ((quotient_surjective s f).comp e₀.symm.surjective)
    (e₁.injective.comp (includeImage_injective s f))
    (imageFactor_normalized s f e₀ e₁ d a hSquare) (e₀ x)
  simpa only [nativeOddImageStalkEquiv,LinearMap.comp_apply,LinearEquiv.coe_coe,e₀.symm_apply_apply] using hx

#print axioms nativeOddImageStalkEquiv_factorThruImage

end Stalk

end
end MumfordUpstream.CurveOddCoefficientImage
