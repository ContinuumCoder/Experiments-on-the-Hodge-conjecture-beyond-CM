import MumfordUpstream.CubicRelativeSupportNormalization

/-! # Coefficient comparison on the actual relative cohomology sheafification unit -/

namespace MumfordUpstream.CubicRelativeCoefficientUnit

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicDivisorLocalOrientation
open MumfordUpstream.CubicRelativeSupportNormalization MumfordUpstream.RelativeCohomologyComparison
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev UZ : ModuleCat.{0} ℤ ⥤ Ab := forget₂ _ _
private abbrev X := ambientTop
private abbrev Z := Set.range witnessInclusion
private abbrev J := Opens.grothendieckTopology X

local instance : UQ.IsLeftAdjoint :=
  ((ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom ℚ)).comp UZ.asEquivalence.toAdjunction).isLeftAdjoint

local instance : UQ.IsRightAdjoint :=
  (UZ.asEquivalence.symm.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ))).isRightAdjoint

/-- The additive coefficient comparison sends a rational relative class to the
same cohomology class before sheafification. -/
theorem ambientDivisorCohomologySheafForgetIso_unit (n : ℕ) (W : Opens X) :
    UQ.map ((divisorSheafificationUnit n).app (op W)) ≫ (ambientDivisorCohomologySheafForgetIso n).hom.hom.app (op W) =
      (supportRelativePresheafIso X Z n).hom.app (op W) ≫
        (toSheafify J (supportRelativeCohomologyPresheaf X Z n)).app (op W) := by
  let P := relativeCohomologyPresheaf Q X Zᶜ n
  let v := toSheafify J (P ⋙ UQ)
  let e := (sheafComposeNatIso J UQ (sheafificationAdjunction J C) (sheafificationAdjunction J Ab)).app P
  let h := UQ.map ((divisorSheafificationUnit n).app (op W))
  let u := v.app (op W)
  let a := e.hom.hom.app (op W)
  let b := e.inv.hom.app (op W)
  let p := (supportRelativePresheafIso X Z n).hom
  let c := ((presheafToSheaf J Ab).map p).hom.app (op W)
  let w := (toSheafify J (supportRelativeCohomologyPresheaf X Z n)).app (op W)
  have h₀ : u ≫ a = h := congrArg (fun f => f.app (op W))
    (sheafComposeNatTrans_fac J UQ (sheafificationAdjunction J C) (sheafificationAdjunction J Ab) P)
  have h₁ : a ≫ b = 𝟙 _ := congrArg (fun f => f.hom.app (op W)) e.hom_inv_id
  have h₂ : p.app (op W) ≫ w = u ≫ c := congrArg (fun f => f.app (op W)) (toSheafify_naturality J p)
  change h ≫ (b ≫ c) = p.app (op W) ≫ w
  calc
    _ = (u ≫ a) ≫ (b ≫ c) := congrArg (· ≫ (b ≫ c)) h₀.symm
    _ = u ≫ ((a ≫ b) ≫ c) := by simp only [Category.assoc]
    _ = u ≫ c := congrArg (u ≫ ·) ((congrArg (· ≫ c) h₁).trans (Category.id_comp c))
    _ = _ := h₂.symm

#print axioms ambientDivisorCohomologySheafForgetIso_unit

end

end MumfordUpstream.CubicRelativeCoefficientUnit
