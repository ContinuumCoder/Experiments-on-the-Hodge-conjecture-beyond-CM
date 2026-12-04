import MumfordUpstream.CubicSupportDeligneComparison
import MumfordUpstream.DerivedRestrictionAdjunction
import MumfordUpstream.DerivedExactTruncationNaturality
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-! # The regular degree-two restriction detects maps into the cubic support truncation -/

namespace MumfordUpstream.CubicSupportRegularUniqueness

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicRegularAmbient
open MumfordUpstream.CubicSupportDeligneComparison MumfordUpstream.CubicSupportExcision
open MumfordUpstream.CubicRegularSupportedComplex MumfordUpstream.DerivedExactTruncation
open MumfordUpstream.DerivedExactTruncationNaturality
open MumfordUpstream.DerivedRestrictionAdjunction
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem hom_ext_of_single {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D]
    (n : ℤ) {K L : DerivedCategory.Plus D} {A B : D}
    (e : K ≅ (DerivedCategory.Plus.singleFunctor D n).obj A)
    (d : L ≅ (DerivedCategory.Plus.singleFunctor D n).obj B)
    {f g : K ⟶ L} (h : (DerivedCategory.Plus.homologyFunctor D n).map f =
      (DerivedCategory.Plus.homologyFunctor D n).map g) : f = g := by
  let i := DerivedCategory.Plus.ι (C := D)
  let a := i.mapIso e ≪≫ (DerivedCategory.Plus.singleFunctorιIso (C := D) n).app A
  let b := i.mapIso d ≪≫ (DerivedCategory.Plus.singleFunctorιIso (C := D) n).app B
  let F := DerivedCategory.singleFunctor D n
  let H := DerivedCategory.homologyFunctor D n
  have hh : H.map (i.map f) = H.map (i.map g) := h
  obtain ⟨p, hp⟩ := F.map_surjective (a.inv ≫ i.map f ≫ b.hom)
  obtain ⟨q, hq⟩ := F.map_surjective (a.inv ≫ i.map g ≫ b.hom)
  have he : H.map (F.map p) = H.map (F.map q) := by
    rw [hp, hq, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hh]
  let j := DerivedCategory.singleFunctorCompHomologyFunctorIso D n
  have hnₚ : H.map (F.map p) ≫ j.hom.app B = j.hom.app A ≫ p := j.hom.naturality p
  have hnq : H.map (F.map q) ≫ j.hom.app B = j.hom.app A ≫ q := j.hom.naturality q
  have hpq : p = q := (cancel_epi (j.hom.app A)).1 (hnₚ.symm.trans ((congrArg (· ≫ j.hom.app B) he).trans hnq))
  apply i.map_injective
  apply (cancel_epi a.inv).1
  apply (cancel_mono b.hom).1
  rw [Category.assoc, Category.assoc, ← hp, ← hq, hpq]

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev X := ambientTop
private abbrev U := ambientRegularOpen
private abbrev W := ambientRegularTop

local instance ambientHasDerived (Y : TopCat.{0}) : HasDerivedCategory (ASh Y) := HasDerivedCategory.standard _
private abbrev F := TopCat.Sheaf.pushforward Ab U.inclusion'
private abbrev G := U.isOpenEmbedding.sheafPullback Ab
local instance F_additive : F.Additive where
  map_add := by intros; rfl
local instance G_additive : G.Additive := OpenRestriction.TopCat.openSheafRestriction_additive X U

private abbrev t := DerivedCategory.Plus.TStructure.t (C := ASh X)
private abbrev K := (t.truncLE 5).obj compactCubicAdditiveSupportModel
private abbrev R := G.rightDerivedFunctorPlus

private theorem regularRestriction_pure : ∃ B : ASh W,
    Nonempty (R.obj K ≅ (DerivedCategory.Plus.singleFunctor (ASh W) 2).obj B) := by
  let s := DerivedCategory.Plus.TStructure.t (C := ASh W)
  let A := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
  let J : CochainComplex.Plus (ASh X) := ⟨A, ⟨0, inferInstance⟩⟩
  let S := DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X ambientComplement
  let L := S.mapCochainComplexPlus.obj J
  let E := G.rightDerivedFunctorPlusUnit.app L
  let e : IsIso E := isIso_rightDerivedUnit_of_exact G L
  let v := rightDerivedExactTruncLEIso G compactCubicAdditiveSupportModel 5
  let B := (TopCat.Sheaf.pushforward Ab regularCubicInclusion).obj
    ((constantSheaf (Opens.grothendieckTopology cubicRegularTop) Ab).obj (AddCommGrpCat.of ℚ))
  let M := (DerivedCategory.Plus.singleFunctor (ASh W) 2).obj B
  let w : R.obj compactCubicAdditiveSupportModel ≅ M := (@asIso _ _ _ _ E e).symm ≪≫ compactCubicRegularSupportedComplexIso
  let : M.IsLE 2 := inferInstance
  let : M.IsLE 5 := s.isLE_of_le M 2 5 (by decide)
  have hM : IsIso ((s.truncLEι 5).app M) := (s.isLE_iff_isIso_truncLEι_app 5 M).1 inferInstance
  exact ⟨_, ⟨v ≪≫ (s.truncLE 5).mapIso w ≪≫ (@asIso _ _ _ _ ((s.truncLEι 5).app M) hM)⟩⟩

/-- To prove equality of two maps into the actual truncated supported injective
complex, it suffices to compare their degree-two maps on the regular ambient open
when the source has the same single-degree restriction property. -/
theorem compactCubicSupportTrunc_hom_ext_of_regularH2 {P : DerivedCategory.Plus (ASh X)} [P.IsLE 5]
    {A : ASh W} (s : R.obj P ≅ (DerivedCategory.Plus.singleFunctor (ASh W) 2).obj A)
    {f g : P ⟶ K} (h : (DerivedCategory.Plus.homologyFunctor (ASh W) 2).map (R.map f) =
      (DerivedCategory.Plus.homologyFunctor (ASh W) 2).map (R.map g)) : f = g := by
  let v := compactCubicSupportExcisionIso
  obtain ⟨B, ⟨d⟩⟩ := regularRestriction_pure
  have hfg : R.map f = R.map g := hom_ext_of_single 2 s d h
  apply (cancel_mono v.hom).1
  apply truncDerivedPushforward_hom_ext G F (OpenRestriction.TopCat.openSheafRestrictionAdjunction X U) 5
  rw [R.map_comp, R.map_comp, hfg]

/-- A map from the shifted intersection complex to the full supported
complex is determined by its degree-two map on the smooth ambient open.
The statement applies to any identification of the source with the actual
lower support truncation. -/
theorem compactCubicSupport_hom_ext_of_regularH2 {P : DerivedCategory.Plus (ASh X)}
    (e : K ≅ P) {f g : P ⟶ compactCubicAdditiveSupportModel}
    (h : (DerivedCategory.Plus.homologyFunctor (ASh W) 2).map (R.map f) =
      (DerivedCategory.Plus.homologyFunctor (ASh W) 2).map (R.map g)) : f = g := by
  let T := compactCubicAdditiveSupportModel
  let H := R ⋙ DerivedCategory.Plus.homologyFunctor (ASh W) 2
  let i := (t.truncLEι 5).app T
  let : P.IsLE 5 := t.isLE_of_iso e 5
  let a := t.liftTruncLE f 5
  let b := t.liftTruncLE g 5
  have ha : a ≫ i = f := t.liftTruncLE_ι _ _
  have hb : b ≫ i = g := t.liftTruncLE_ι _ _
  have hi : IsIso (H.map i) := by
    let s := DerivedCategory.Plus.TStructure.t (C := ASh W)
    let F₀ := DerivedCategory.Plus.homologyFunctor (ASh W) 2
    let u := rightDerivedExactTruncLEIso G T 5
    have hu : u.hom ≫ (s.truncLEι 5).app (R.obj T) = R.map i :=
      rightDerivedExactTruncLEIso_hom_comp_ι G T 5
    let : IsIso (F₀.map ((s.truncLEι 5).app (R.obj T))) :=
      truncLEι_cohomology_isIso (R.obj T) 5 2 (by decide)
    change IsIso (F₀.map (R.map i))
    rw [← hu, F₀.map_comp]
    infer_instance
  let : IsIso (H.map i) := hi
  obtain ⟨B,⟨s⟩⟩ := regularRestriction_pure
  have hab : a = b := by
    apply compactCubicSupportTrunc_hom_ext_of_regularH2 (R.mapIso e.symm ≪≫ s)
    change H.map a = H.map b
    apply (cancel_mono (H.map i)).1
    rw [← H.map_comp, ← H.map_comp, ha, hb]
    exact h
  rw [← ha, ← hb, hab]

#print axioms compactCubicSupportTrunc_hom_ext_of_regularH2
#print axioms compactCubicSupport_hom_ext_of_regularH2

end

end MumfordUpstream.CubicSupportRegularUniqueness
