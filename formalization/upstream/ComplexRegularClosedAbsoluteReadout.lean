import MumfordUpstream.RegularOrientationBettiSquare
import MumfordUpstream.ComplexClosedSingleDeshiftReadout
import MumfordUpstream.AdditiveClosedSingleReadout
import MumfordUpstream.AbsoluteFromNativeStandardTarget

/-! Read the additive orientation source as the ordinary absolute
Betti class of its actual complex smooth divisor. -/

namespace MumfordUpstream.ComplexRegularSupportLine

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexClosedSinglePushforward
open MumfordUpstream.ComplexAdditiveSingleDeshift
open MumfordUpstream.ClosedGlobalTopNaturality
open MumfordUpstream.AdditiveClosedSingleReadout
open MumfordUpstream.AbsoluteFromNativeStandardTarget
open MumfordUpstream.FieldConstantSheafOrientation
open MumfordUpstream.SingularResolutionGlobalSections
open MumfordUpstream.DerivedCompositeShift
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
set_option maxRecDepth 13500

private abbrev C := ModuleCat.{0} ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev UC : C ⥤ B := forget₂ _ _
private abbrev S (X : TopCat.{0}) := X.Sheaf C
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev U := complexSheafUnderlying
private abbrev Pc {X Y : TopCat.{0}} (i : X ⟶ Y) := TopCat.Sheaf.pushforward C i
private abbrev Γc (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) C
private abbrev Γa (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) B

local instance normalClosedCSheaf (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance normalClosedASheaf (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance normalClosedC : HasDerivedCategory C := HasDerivedCategory.standard _
local instance normalClosedA : HasDerivedCategory B := HasDerivedCategory.standard _
local instance normalClosedΓc (X : TopCat.{0}) : (Γc X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) C).right_adjoint_additive
local instance normalClosedΓa (X : TopCat.{0}) : (Γa X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) B).right_adjoint_additive
local instance normalClosedΓcShift (X : TopCat.{0}) : (Γc X).rightDerivedFunctorPlus.CommShift ℤ :=
  standardRightDerivedCommShift (Γc X)
local instance normalClosedΓaShift (X : TopCat.{0}) : (Γa X).rightDerivedFunctorPlus.CommShift ℤ :=
  standardRightDerivedCommShift (Γa X)

private abbrev Qc (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)
private abbrev Qa (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev Hc (n : ℤ) := DerivedCategory.Plus.homologyFunctor C n
private abbrev Ha (n : ℤ) := DerivedCategory.Plus.homologyFunctor B n

variable {D X : TopCat.{0}} [MetrizableSpace X] [MetrizableSpace D]
  [StronglyLocallyContractibleSpace X] [StronglyLocallyContractibleSpace D]
  (i : D ⟶ X) (hi : Topology.IsClosedEmbedding i)

private abbrev L := fieldConstantSheaf ℂ D
private abbrev c := singularGlobalComparison (T := D) 4
private abbrev f := closedComplexSingleGlobalMap i hi (L (D := D)) 2
private abbrev g := closedAdditiveSingleGlobalMap i hi (L (D := D)) 2
private abbrev q := (DerivedCategory.Plus.singleFunctor (A X) 2).obj ((U X).obj ((Pc i).obj (L (D := D))))
private abbrev b := (derivedGlobalTopIso X).app (q i)
private abbrev d := complexUnderlyingSingleDeshift (L (D := D))
private abbrev dc := complexDeshiftSingle (L (D := D))

private theorem complexClosedAbsolute_hom :
    (closedComplexModuleConstantBettiIso i hi 4).hom =
    (Hc 6).map (f i hi) ≫ dc (D := D) ≫ (c (D := D)).hom := by
  simp only [closedComplexModuleConstantBettiIso,closedComplexSingleGlobalMap,complexDeshiftSingle,
    Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Functor.mapIso_inv,Functor.map_comp,Category.assoc]
  rfl

private theorem complexAbsoluteStandard_hom :
    (complexAbsoluteStandardFromNative D 4).hom =
      UC.map (c (D := D)).inv ≫ complexUnderlyingSingleReadout D (L (D := D)) 0 4 := by
  simp only [complexAbsoluteStandardFromNative,complexUnderlyingSingleReadout,
    Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
  rfl

private theorem orientationSource_hom :
    (regularComplexOrientationSourceGlobalUnderlying i 6).hom =
      complexUnderlyingSingleReadout X ((Pc i).obj (L (D := D))) 2 6 ≫ (Ha 6).map (b i).hom := by
  rw [regularComplexOrientationSourceGlobalUnderlying_cochain]
  simp only [complexUnderlyingSingleReadout,Iso.trans_hom,Functor.mapIso_hom,Category.assoc]
  rfl

private theorem closedReadout_hom :
    (additiveClosedSingleReadout i hi 2 4).hom.app ((U D).obj (L (D := D))) =
      (Ha 6).map (b i).inv ≫ (Ha 6).map (g i hi) ≫ d (D := D) := by
  let S := (DerivedCategory.Plus.singleFunctor (A D) 0).obj ((U D).obj (L (D := D)))
  let J := (Γa D).rightDerivedFunctorPlus
  let a := (((DerivedCategory.Plus.singleFunctors (A D)).shiftIso (-2 : ℤ) 2 0 (by decide)).inv.app
    ((U D).obj (L (D := D))))
  let c := ((J.commShiftIso (-2 : ℤ)).hom.app S)
  let t := ((Ha 0).shiftIso (-2 : ℤ) 6 4 (by decide)).hom.app (J.obj S)
  have hd : d (D := D) = (Ha 6).map (J.map a ≫ c) ≫ t := rfl
  rw [additiveClosedSingleReadout_hom_app,additiveClosedSingleDerivedIso_hom_app,hd]
  simp only [closedAdditiveSingleGlobalMap,Functor.map_comp,Category.assoc]
  rfl

/-- Reading the degree-two closed coefficient line recovers the
ordinary complex Betti class without a further scalar. -/
theorem absoluteBettiToAdditiveNormalSource_closedReadout :
    (absoluteBettiToAdditiveNormalSource i hi).hom ≫
      (additiveClosedSingleReadout i hi 2 4).hom.app ((U D).obj (L (D := D))) =
    (complexAbsoluteStandardFromNative D 4).hom := by
  let A₀ := closedComplexModuleConstantBettiIso i hi 4
  let e := complexUnderlyingSingleReadout X ((Pc i).obj (L (D := D))) 2 6
  let e' := complexUnderlyingSingleReadout D (L (D := D)) 2 6
  let α := complexUnderlyingSingleReadout D (L (D := D)) 0 4
  let m := UC.map ((Hc 6).map (f i hi))
  let t := (Ha 6).map (g i hi)
  let v := UC.map (dc (D := D))
  let r := UC.map (c (D := D)).hom
  let γ := UC.map (c (D := D)).inv
  have h₁ : m ≫ e' = e ≫ t := closedSingleGlobalMap_underlying i hi (L (D := D)) 2 6
  have h₂ : e' ≫ d (D := D) = v ≫ α := complexUnderlyingSingleReadout_deshift (L (D := D))
  have h₀ : UC.map A₀.hom = m ≫ v ≫ r := by
    rw [complexClosedAbsolute_hom,UC.map_comp,UC.map_comp]
  apply (cancel_epi (UC.map A₀.hom)).mp
  rw [absoluteBettiToAdditiveNormalSource,complexAbsoluteStandard_hom,closedReadout_hom]
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
  change UC.map A₀.hom ≫ UC.map A₀.inv ≫
      (regularComplexOrientationSourceGlobalUnderlying i 6).hom ≫
        (Ha 6).map (b i).inv ≫ t ≫ d (D := D) =
    UC.map A₀.hom ≫ γ ≫ α
  have hA : UC.map A₀.hom ≫ UC.map A₀.inv = 𝟙 _ := (UC.mapIso A₀).hom_inv_id
  rw [← Category.assoc (UC.map A₀.hom), hA, Category.id_comp]
  rw [orientationSource_hom]
  simp only [Category.assoc]
  have hcancel := ((Ha 6).mapIso (b i)).hom_inv_id_assoc (t ≫ d (D := D))
  change (Ha 6).map (b i).hom ≫ (Ha 6).map (b i).inv ≫ t ≫ d (D := D) = _ at hcancel
  rw [hcancel]
  change e ≫ t ≫ d (D := D) = UC.map A₀.hom ≫ γ ≫ α
  have hγ : r ≫ γ = 𝟙 _ := (UC.mapIso (c (D := D))).hom_inv_id
  calc
    _ = m ≫ e' ≫ d (D := D) :=
      (Category.assoc e t (d (D := D))).symm.trans
        ((congrArg (· ≫ d (D := D)) h₁.symm).trans (Category.assoc m e' (d (D := D))))
    _ = m ≫ v ≫ α := congrArg (m ≫ ·) h₂
    _ = _ := by
      rw [h₀]
      simp only [Category.assoc]
      rw [← Category.assoc r γ, hγ, Category.id_comp]

#print axioms absoluteBettiToAdditiveNormalSource_closedReadout

end
end MumfordUpstream.ComplexRegularSupportLine
