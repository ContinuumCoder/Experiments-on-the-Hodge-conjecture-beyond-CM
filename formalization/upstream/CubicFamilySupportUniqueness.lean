import MumfordUpstream.CubicFamilyIntrinsicIH
import MumfordUpstream.CubicFamilyDerivedSupportDeck
import MumfordUpstream.CubicSupportRegularUniqueness
import MumfordUpstream.OpenRestrictionCounit
import Mumford.SingleDegreeNormalization

/-! The normalization of the geometric degree-two support map on the regular
open determines the entire lower supported comparison for the moving cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex
open Mumford.CurveDerivedPushforward Mumford.SingleDegreeNormalization
open MumfordUpstream.NativeSupportInjectiveModel MumfordUpstream.CubicSupportExcision
open MumfordUpstream.DerivedExactTruncation MumfordUpstream.DerivedRestrictionAdjunction
open MumfordUpstream.CubicSupportRegularUniqueness
open MumfordUpstream.OpenRestrictionCounit MumfordUpstream.DerivedRestrictionTruncation
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev X := ambientTop
private abbrev U (q : CubicPlaneParameter) := cubicFamilyAmbientRegular q
private abbrev W (q : CubicPlaneParameter) := cubicFamilyAmbientRegularTop q
private abbrev G (q : CubicPlaneParameter) := (U q).isOpenEmbedding.sheafPullback Ab
private abbrev F (q : CubicPlaneParameter) := TopCat.Sheaf.pushforward Ab (U q).inclusion'
private abbrev O (q : CubicPlaneParameter) := cubicFamilyComplement q

local instance ambientHasDerived (Y : TopCat.{0}) : HasDerivedCategory (ASh Y) := HasDerivedCategory.standard _
local instance familySupportUniquenessAmbientDerived : HasDerivedCategory (ASh X) :=
  HasDerivedCategory.standard _
local instance F_additive (q : CubicPlaneParameter) : (F q).Additive where map_add := by intros; rfl
local instance G_additive (q : CubicPlaneParameter) : (G q).Additive :=
  OpenRestriction.TopCat.openSheafRestriction_additive X (U q)
local instance familySupportUniquenessRestrictionLimits (q : CubicPlaneParameter) :
    PreservesFiniteLimits (G q) := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteLimits X (U q)
local instance familySupportUniquenessRestrictionColimits (q : CubicPlaneParameter) :
    PreservesFiniteColimits (G q) := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteColimits X (U q)
local instance familySupportUniquenessSupportAdditive (q : CubicPlaneParameter) :
    (DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X (O q)).Additive where
  map_add := by
    intro F G f g
    apply (cancel_mono (kernel.ι _)).1
    rw [Preadditive.add_comp]
    simp [DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside,Preadditive.comp_add]

private abbrev t := DerivedCategory.Plus.TStructure.t (C := ASh X)
private abbrev K (q : CubicPlaneParameter) := supportedInjectiveModel X (O q)
private abbrev T (q : CubicPlaneParameter) := (t.truncLE 5).obj (K q)
private abbrev R (q : CubicPlaneParameter) := (G q).rightDerivedFunctorPlus
private abbrev Q (q : CubicPlaneParameter) := (F q).rightDerivedFunctorPlus
private abbrev H (q : CubicPlaneParameter) := DerivedCategory.Plus.homologyFunctor (ASh (W q)) 2
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev S := TopCat.Sheaf.pushforward Ab E.hom
local instance S_additive : S.Additive where map_add := by intros; rfl

private def regularRestriction_singleIso (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2)) :
    (R q).obj (T q) ≅ (DerivedCategory.Plus.singleFunctor (ASh (W q)) 2).obj (cubicFamilyRegularAdditiveConstant q) := by
  let s := DerivedCategory.Plus.TStructure.t (C := ASh (W q))
  let I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
  let J : CochainComplex.Plus (ASh X) :=
    ⟨I,⟨0,SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE X⟩⟩
  let v := (DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X (O q)).mapCochainComplexPlus.obj J
  let e := (G q).rightDerivedFunctorPlusUnit.app v
  let E := (@asIso _ _ _ _ e (isIso_rightDerivedUnit_of_exact (G q) v)).symm ≪≫
    cubicFamilyRegularSupportedComplexIso q hJ
  let M := (DerivedCategory.Plus.singleFunctor (ASh (W q)) 2).obj (cubicFamilyRegularAdditiveConstant q)
  let : M.IsLE 2 := inferInstance
  let : M.IsLE 5 := s.isLE_of_le M 2 5 (by decide)
  have hM : IsIso ((s.truncLEι 5).app M) := (s.isLE_iff_isIso_truncLEι_app 5 M).1 inferInstance
  exact rightDerivedExactTruncLEIso (G q) (K q) 5 ≪≫ (s.truncLE 5).mapIso E ≪≫
    (@asIso _ _ _ _ ((s.truncLEι 5).app M) hM)

private theorem familyComplement_le_regular_of_exact (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2)) :
    O q ≤ U q := by
  apply cubicFamilyComplement_le_regular q
  rw [← hJ]
  intro x hx a ha
  exact ((mem_cubicProjectiveJacobianLocus (coefficients q.rows q.2) x).mp hx a ha).1

/-- Equality of maps into the moving cubic's lower support truncation is
detected on degree two of the derived restriction to the regular open. -/
theorem cubicFamilySupportTrunc_hom_ext_of_regularH2 (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2))
    {P : DerivedCategory.Plus (ASh X)} [P.IsLE 5] {B : ASh (W q)}
    (u : (R q).obj P ≅ (DerivedCategory.Plus.singleFunctor (ASh (W q)) 2).obj B)
    {f g : P ⟶ T q} (h : (H q).map ((R q).map f) = (H q).map ((R q).map g)) : f = g := by
  let s := range (movingSectionAmbientPoint q.rows q.2)
  let e := finiteSupportExcisionIso s (finite_range _) (O q) (familyComplement_le_regular_of_exact q hJ)
  have hfg := hom_ext_of_single 2 u (regularRestriction_singleIso q (le_of_eq hJ)) h
  apply (cancel_mono e.hom).1
  apply truncDerivedPushforward_hom_ext (G q) (F q) (OpenRestriction.TopCat.openSheafRestrictionAdjunction X (U q)) 5
  rw [Functor.map_comp,Functor.map_comp,hfg]

/-- For the moving cubic, an isomorphism of its lower supported complex
is equivariant as soon as the genuine regular degree-two square commutes. -/
theorem cubicFamilySupportDeck_of_regularH2 (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2))
    {P : DerivedCategory.Plus (ASh X)} (e : T q ≅ P) (u : P ≅ S.rightDerivedFunctorPlus.obj P)
    (h : (H q).map ((R q).map (e.hom ≫ u.hom)) =
      (H q).map ((R q).map ((cubicFamilyDerivedSupportTruncDeckIso q 5).hom ≫ S.rightDerivedFunctorPlus.map e.hom))) :
    e.hom ≫ u.hom = (cubicFamilyDerivedSupportTruncDeckIso q 5).hom ≫ S.rightDerivedFunctorPlus.map e.hom := by
  let j := S.rightDerivedFunctorPlus.mapIso e.symm ≪≫ (cubicFamilyDerivedSupportTruncDeckIso q 5).symm
  apply (cancel_mono j.hom).mp
  apply cubicFamilySupportTrunc_hom_ext_of_regularH2 q hJ (regularRestriction_singleIso q (le_of_eq hJ))
  let Z := R q ⋙ H q
  change Z.map ((e.hom ≫ u.hom) ≫ j.hom) =
    Z.map (((cubicFamilyDerivedSupportTruncDeckIso q 5).hom ≫ S.rightDerivedFunctorPlus.map e.hom) ≫ j.hom)
  exact (Z.map_comp _ _).trans ((congrArg (· ≫ Z.map j.hom) h).trans (Z.map_comp _ _).symm)

private def regularDerivedComparison (q : CubicPlaneParameter) {L : DerivedCategory.Plus (ASh X)}
    (v : T q ≅ L)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2))
    (h : (H q).obj ((R q).obj (T q)) ≅ (H q).obj ((R q).obj L)) :
    { e : (R q).obj (T q) ≅ (R q).obj L // (H q).map e.hom = h.hom } := by
  let C := ASh (W q)
  let A := (R q).obj (T q)
  let B := (R q).obj L
  let D := DerivedCategory.Plus.singleFunctor C 2
  let p := regularRestriction_singleIso q hJ
  let r := ((R q).mapIso v).symm ≪≫ p
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let : A.IsLE 2 := t.isLE_of_iso p.symm 2
  let : A.IsGE 2 := t.isGE_of_iso p.symm 2
  let : B.IsLE 2 := t.isLE_of_iso r.symm 2
  let : B.IsGE 2 := t.isGE_of_iso r.symm 2
  let e := singleDegreeIso A 2 ≪≫ D.mapIso h ≪≫ (singleDegreeIso B 2).symm
  refine ⟨e,?_⟩
  have hn := singleDegreeIso_natural 2 e.hom
  have he : (singleDegreeIso A 2).hom ≫ D.map h.hom = e.hom ≫ (singleDegreeIso B 2).hom := by
    change (singleDegreeIso A 2).hom ≫ D.map h.hom =
      ((singleDegreeIso A 2).hom ≫ D.map h.hom ≫ (singleDegreeIso B 2).inv) ≫ (singleDegreeIso B 2).hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hmap := (cancel_epi (singleDegreeIso A 2).hom).mp (he.trans hn)
  let v := singleCohomologyIso C 2
  apply (cancel_epi (v.hom.app ((H q).obj A))).mp
  have hx := (v.hom.naturality ((H q).map e.hom)).symm.trans
    ((congrArg (fun s => (H q).map s ≫ v.hom.app ((H q).obj B)) hmap.symm).trans (v.hom.naturality h.hom))
  exact hx

/-- An isomorphism of the lower support of the moving cubic may be
normalized by its prescribed map of the regular degree-two sheaves. -/
def cubicFamilySupportComparison_normalized (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2))
    {L : DerivedCategory.Plus (ASh X)} (v : T q ≅ L)
    (h : (H q).obj ((R q).obj (T q)) ≅ (H q).obj ((R q).obj L)) :
    { e : T q ≅ L // (H q).map ((R q).map e.hom) = h.hom } := by
  let s := range (movingSectionAmbientPoint q.rows q.2)
  let E := finiteSupportExcisionIso s (finite_range _) (O q) (familyComplement_le_regular_of_exact q hJ)
  let A := (DerivedCategory.Plus.Q (C := ASh (W q))).obj (cubicFamilyRegularSupportComplex q)
  let t := DerivedCategory.Plus.TStructure.t (C := ASh (W q))
  let w := cubicFamilyRegularSupportedComplexIso q (le_of_eq hJ)
  let : A.IsLE 2 := t.isLE_of_iso w.symm 2
  let : A.IsLE 5 := t.isLE_of_le A 2 5 (by decide)
  let a := OpenRestriction.TopCat.openSheafRestrictionAdjunction X (U q)
  let hA := openSheafRestrictionCounit_isIso X (U q)
  let e := regularDerivedComparison q v (le_of_eq hJ) h
  let w₀ := liftLowerRestrictionIso (G q) (F q) a hA 5 E (v.symm ≪≫ E) e.val
  refine ⟨w₀,?_⟩
  change (H q).map ((R q).map (liftLowerRestrictionIso (G q) (F q) a hA 5 E (v.symm ≪≫ E) e.val).hom) = _
  rw [liftLowerRestrictionIso_restriction (G q) (F q) a hA 5 E (v.symm ≪≫ E) e.val]
  exact e.property

#print axioms cubicFamilySupportTrunc_hom_ext_of_regularH2
#print axioms cubicFamilySupportDeck_of_regularH2
#print axioms cubicFamilySupportComparison_normalized

end

end MumfordUpstream.CubicAmbientTopology
