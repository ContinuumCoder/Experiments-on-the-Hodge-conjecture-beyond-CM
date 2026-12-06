import MumfordUpstream.CubicNormalizedIntrinsicDeck
import MumfordUpstream.CubicWitnessRegularConnected

/-! Any two ambient comparisons become proportional through the same
rational orientation line on the connected regular divisor. -/

namespace MumfordUpstream.CubicOrientedDeligneComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open CubicAmbientTopology CubicRegularAmbient CubicSupportDeligneComparison CubicSupportNormalizedLift
open CubicNormalizedIntrinsicDeck CubicIntrinsicShiftedImageDeck CubicSupportRegularUniqueness
open CubicWitnessFiniteAffineAmbient RationalCoefficientFullFaithfulness
open RationalOrientationSheaf RationalTopologicalDirectImage
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev X : TopCat.{0} := ambientTop
private abbrev W : TopCat.{0} := ambientRegularTop
private abbrev K := compactCubicAdditiveSupportModel
private abbrev L := (rationalSheafPushforward regularCubicInclusion).obj (constantRationalSheaf cubicRegularTop)
private abbrev U := rationalSheafForget W
private abbrev A := ambientRegularOpen.isOpenEmbedding.sheafPullback Ab

local instance : HasDerivedCategory (X.Sheaf Ab) := HasDerivedCategory.standard _
local instance : HasDerivedCategory (W.Sheaf Ab) := HasDerivedCategory.standard _
local instance : A.Additive := OpenRestriction.TopCat.openSheafRestriction_additive X ambientRegularOpen
local instance : PreservesFiniteLimits A := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteLimits X ambientRegularOpen
local instance : PreservesFiniteColimits A := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteColimits X ambientRegularOpen
local instance : U.Additive := rationalSheafForgetAdditive W

private abbrev t := DerivedCategory.Plus.TStructure.t (C := X.Sheaf Ab)
private abbrev S := (t.truncLE 5).obj K
private abbrev D := compactShiftedAdditiveImage
private abbrev H := A.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor (W.Sheaf Ab) 2
private abbrev j := (t.truncLEι 5).app K

local instance : H.Additive := by
  let e := DerivedExactCohomologyFunctor.derivedExactCohomologyNatIso A 2
  let : (DerivedCategory.Plus.homologyFunctor (X.Sheaf Ab) 2 ⋙ A).Additive := inferInstance
  exact Functor.additive_of_iso e.symm

private theorem constantLine_not_isZero : ¬ IsZero L := by
  intro h
  letI : PathConnectedSpace cubicRegularTop := cubicRegularTop_pathConnected
  let x : cubicRegularTop := Classical.choice inferInstance
  let F := rationalStalkFunctor (regularCubicInclusion x)
  let : F.Additive := by dsimp [F,rationalStalkFunctor]; infer_instance
  let e := (constantStalkIso x) ≪≫
    ((stalkRationalPushforwardIso regularCubicInclusion
      regularCubicInclusion_isClosedEmbedding.isEmbedding.isInducing x).app
      (constantRationalSheaf cubicRegularTop)).symm
  have hQ := e.isZero_iff.mpr (F.map_isZero h)
  have hid : 𝟙 (ModuleCat.of ℚ ℚ) = 0 := hQ.eq_of_src _ _
  exact one_ne_zero (ConcreteCategory.congr_hom hid (1 : ℚ))

theorem regularOrientationScalar (e₁ e₂ : S ≅ D) :
    ∃ r : ℚ, r ≠ 0 ∧ (r.den : ℤ) • (e₁.inv ≫ j) = r.num • (e₂.inv ≫ j) := by
  let F := rationalSheafForget_fullyFaithful W
  let b : H.obj S ≅ U.obj L := compactSupportRegularLineH2Iso
  let i : H.obj S ≅ H.obj S := H.mapIso (e₂ ≪≫ e₁.symm)
  let m : U.obj L ≅ U.obj L := b.symm ≪≫ i ≪≫ b
  let v : L ≅ L := F.preimageIso m
  obtain ⟨r,hr⟩ := cubicRegularSupport_endomorphism_scalar v.hom
  have hr₀ : r ≠ 0 := by
    intro h
    have hz : v.hom = 0 := by simpa [h] using hr
    have hz' : 𝟙 L = 0 := by rw [← v.hom_inv_id, hz, zero_comp]
    exact constantLine_not_isZero ((IsZero.iff_id_eq_zero L).mpr hz')
  refine ⟨r,hr₀,?_⟩
  have hmul : ((r.den : ℤ) : ℚ) * r = (r.num : ℚ) := by
    have h : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hh := (div_eq_iff h).mp (Rat.num_div_den r)
    simpa only [Int.cast_natCast,mul_comm] using hh.symm
  have hv : (r.den : ℤ) • v.hom = r.num • 𝟙 L := by
    rw [hr,← Int.cast_smul_eq_zsmul ℚ,smul_smul,hmul,Int.cast_smul_eq_zsmul]
  have hm : (r.den : ℤ) • m.hom = r.num • 𝟙 (U.obj L) := by
    have hV : U.map v.hom = m.hom := F.map_preimage m.hom
    simpa only [Functor.map_zsmul,hV,U.map_id] using congrArg U.map hv
  have hi : (r.den : ℤ) • i.hom = r.num • 𝟙 (H.obj S) := by
    apply (cancel_epi b.inv).mp
    apply (cancel_mono b.hom).mp
    simpa only [m,Iso.trans_hom,Iso.symm_hom,Category.assoc,Preadditive.comp_zsmul,Preadditive.zsmul_comp,
      Category.id_comp,b.inv_hom_id]
      using hm
  apply compactCubicSupport_hom_ext_of_regularH2 e₁
  change H.map ((r.den : ℤ) • (e₁.inv ≫ j)) = H.map (r.num • (e₂.inv ≫ j))
  have hnormal : H.map e₂.inv ≫ i.hom = H.map e₁.inv := by
    change H.map e₂.inv ≫ H.map (e₂.hom ≫ e₁.inv) = _
    rw [← H.map_comp,e₂.inv_hom_id_assoc]
  calc
    _ = H.map e₂.inv ≫ ((r.den : ℤ) • i.hom) ≫ H.map j := by
      rw [Functor.map_zsmul,H.map_comp,← Category.assoc,Preadditive.comp_zsmul,Preadditive.zsmul_comp,hnormal]
    _ = _ := by
      rw [hi,← Category.assoc,Preadditive.comp_zsmul,Preadditive.zsmul_comp,Category.comp_id,
        Functor.map_zsmul,H.map_comp]

/-- A single nonzero rational scalar relates the two globally defined
support morphisms after normalization on the regular divisor. -/
theorem compactShiftedOrientedSupportIso_scalar :
    ∃ r : ℚ, r ≠ 0 ∧ (r.den : ℤ) • (compactShiftedOrientedSupportIso.inv ≫ j) =
      r.num • (compactNormalizedIntrinsicSupportIso.inv ≫ j) :=
  regularOrientationScalar compactShiftedOrientedSupportIso compactNormalizedIntrinsicSupportIso

#print axioms compactShiftedOrientedSupportIso_scalar

end
end MumfordUpstream.CubicOrientedDeligneComparison
