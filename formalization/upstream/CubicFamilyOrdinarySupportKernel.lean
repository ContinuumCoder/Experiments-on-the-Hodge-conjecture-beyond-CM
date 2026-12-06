import MumfordUpstream.CubicFamilyDerivedSupportDeck
import MumfordUpstream.CubicFamilySupportLine
import MumfordUpstream.CubicGeometricRelativeKernel

/-! The lower supported complex of the moving cubic maps to the joint
kernel of the two point germs in ordinary relative Betti cohomology. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Set Opposite HomologicalComplex
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientSeparation MumfordUpstream.CubicRelativePurity
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.RelativeSupportPullback
open MumfordUpstream.InvariantOpenDerivedSupportBetti MumfordUpstream.FlasqueSectionTruncation
open MumfordUpstream.SupportedSingularCohomologySheaf MumfordUpstream.SupportedSingularDeckSections
open MumfordUpstream.SectionCohomologyNaturality
open MumfordUpstream.DerivedHomologicalFunctor
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev X := ambientTop
private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev A (T : TopCat.{0}) := T.Sheaf Ab
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev U (q : CubicPlaneParameter) := cubicFamilyComplement q
private abbrev Z (q : CubicPlaneParameter) := range (cubicFamilyClosedInclusion q)
private abbrev K (q : CubicPlaneParameter) : CochainComplex.Plus (A X) :=
  ⟨supportedInjectiveComplex X (U q), ⟨0,cubicFamilySupportedInjectiveComplex_isStrictlyGE q⟩⟩
private abbrev S (q : CubicPlaneParameter) := supportedSingularComplex X (U q)
private abbrev f (q : CubicPlaneParameter) :=
  SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X compactAmbient_contractibleOpenBasis (U q)

local instance ordinarySupportSheafDerived (T : TopCat.{0}) : HasDerivedCategory (A T) := HasDerivedCategory.standard _
local instance ordinarySupportAmbientDerived : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance ordinarySupportGroupDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance ordinarySupportHausdorff : T2Space X := compactAmbient_t2Space
local instance ordinarySupportParacompact : ∀ V : Opens X, ParacompactSpace V := compactAmbient_open_paracompact
local instance ordinarySupportGlobalAdditive : Γ.Additive :=
  FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor_additive (X := X)
local instance ordinarySupportStrictGE (q : CubicPlaneParameter) : (K q).obj.IsStrictlyGE 0 :=
  cubicFamilySupportedInjectiveComplex_isStrictlyGE q
local instance ordinarySupportGlobalLimits : PreservesFiniteLimits Γ := by
  let : Γ.IsRightAdjoint :=
    (constantSheafAdj (Opens.grothendieckTopology X) Ab (isTerminalTop : IsTerminal (⊤ : Opens X))).isRightAdjoint
  infer_instance

private abbrev P := Γ.rightDerivedFunctorPlus
private abbrev t := DerivedCategory.Plus.TStructure.t (C := A X)
private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 6
private abbrev G := P ⋙ H
private abbrev T (q : CubicPlaneParameter) := (t.triangleLEGT 5).obj ((DerivedCategory.Plus.Q (C := A X)).obj (K q))
private abbrev V (q : CubicPlaneParameter) := relativeSingularCohomology Q X (U q : Set X) 6
private abbrev W := (⊤ : Opens X)
private abbrev β (q : CubicPlaneParameter) := relativeBettiDerivedSupportIso X (U q) 6 compactAmbient_contractibleOpenBasis

private theorem K_flasque (q : CubicPlaneParameter) (n : ℤ) : ((K q).obj.X n).IsFlasque := by
  let I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
  let : Injective (I.X n) := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_injective X n
  let : (I.X n).IsFlasque := InjectiveFlasque.TopCat.injective_isFlasque X _
  exact FlasqueSections.TopCat.Sheaf.sheafSectionsSupportedOutside_isFlasque X (U q) (I.X n)

private abbrev c (q : CubicPlaneParameter) := sectionComparison X (K q) 6 0 (K_flasque q)

private def e (q : CubicPlaneParameter) :
    (rationalSheafForget X).obj (cubicFamilyRelativeSheaf q 6) ≅ (K q).obj.homology 6 := by
  have hq := SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex_quasiIso X
    compactAmbient_contractibleOpenBasis (U q)
  have hi : IsIso (homologyMap (f q) (6 : ℤ)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hq.quasiIsoAt (6 : ℤ))
  exact relativeBettiToSupportedCohomologySheafIso X compactAmbient_open_paracompact (U q) 6 ≪≫
    (@asIso _ _ _ _ (homologyMap (f q) (6 : ℤ)) hi)

private theorem injectiveToRelativeClass_square (q : CubicPlaneParameter) :
    ((β q).hom ≫ (c q).hom) ≫ sectionCohomologyToSheafSection X (K q).obj 6 W =
      UQ.map (relativeClassToSections X (Z q) 6) ≫ (e q).hom.hom.app (op W) := by
  let z := (HomologicalComplex.homologyFunctor C (.up ℕ) 6).mapIso (relativeCochainPresheafTopIso Q X (U q : Set X))
  let a := (extendedRelativeBettiToSupportedSectionsIso X (U q) W 6).hom
  let b := (relativeBettiToSupportedCohomologySheafIso X compactAmbient_open_paracompact (U q) 6).hom.hom.app (op W)
  let u := UQ.map ((cubicFamilyRelativeSheafUnit q 6).app (op W))
  let d := homologyMap (((Γ.mapHomologicalComplex (.up ℤ))).map (f q)) 6
  let p := (homologyMap (f q) 6).hom.app (op W)
  let s := sectionCohomologyToSheafSection X (S q) 6 W
  let k := sectionCohomologyToSheafSection X (K q).obj 6 W
  have ha : u ≫ b = a ≫ s := relativeBettiToSupportedCohomologySheafIso_unit X compactAmbient_open_paracompact (U q) 6 W
  have hp : d ≫ k = s ≫ p := sectionCohomologyToSheafSection_naturality X (f q) 6 W
  have he : (e q).hom.hom.app (op W) = b ≫ p := rfl
  have hβ : (β q).hom ≫ (c q).hom = UQ.map z.inv ≫ a ≫ d :=
    relativeBettiDerivedSupportIso_hom_section X (U q) 6 compactAmbient_contractibleOpenBasis
  change ((β q).hom ≫ (c q).hom) ≫ k = UQ.map (z.inv ≫ (cubicFamilyRelativeSheafUnit q 6).app (op W)) ≫ (e q).hom.hom.app (op W)
  calc
    _ = UQ.map z.inv ≫ a ≫ (d ≫ k) := by rw [hβ]; simp only [Category.assoc]
    _ = UQ.map z.inv ≫ (a ≫ s) ≫ p := by rw [hp]; simp only [Category.assoc]
    _ = UQ.map z.inv ≫ u ≫ (b ≫ p) := by rw [← ha]; simp only [Category.assoc]
    _ = _ := by rw [he,UQ.map_comp]; exact (Category.assoc _ _ _).symm

private theorem relativeSixStalk_isZero_off (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2))
    (x : X) (hx : x ∉ range (movingSectionAmbientPoint q.rows q.2)) :
    IsZero ((cubicFamilyRelativeSheaf q 6).presheaf.stalk x) := by
  by_cases h : x ∈ Z q
  · obtain ⟨a,rfl⟩ := h
    exact (cubicFamilyRelativeSheafStalkIso q 6 a.val).isZero_iff.mpr
      (cubicFamilyRelativeCohomologyStalk_isZero q a (fun h' => hx (hJ h')) 6 (by decide))
  · exact cubicFamilyRelativeSheafStalk_isZero_off q 6 x h

private theorem relativeSixClass_zero_iff_points (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2))
    (x : V q) : relativeClassToSections X (Z q) 6 x = 0 ↔ ∀ j, cubicFamilyRelativePointGerm q 6 j x = 0 := by
  let F := cubicFamilyRelativeSheaf q 6
  let y := relativeClassToSections X (Z q) 6 x
  constructor
  · intro hy j
    change F.presheaf.germ ⊤ _ (by trivial) y = 0
    rw [show y = 0 from hy,map_zero]
  · intro hy
    apply TopCat.Presheaf.section_ext F
    intro p hp
    rw [map_zero]
    by_cases hz : p ∈ range (movingSectionAmbientPoint q.rows q.2)
    · obtain ⟨j,rfl⟩ := hz
      exact hy j
    · have hn := relativeSixStalk_isZero_off q hJ p hz
      let g := F.presheaf.germ ⊤ p hp
      exact (ConcreteCategory.congr_hom (hn.eq_of_tgt g 0) y).trans rfl

/-- The actual lower supported inclusion for every moving cubic is
equivalent to vanishing of both ordinary relative germs. -/
theorem cubicFamilyLowerSupport_range_iff_pointGerms (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2))
    (x : V q) : (β q).hom x ∈ (G.map (T q).mor₁).hom.range ↔ ∀ j, cubicFamilyRelativePointGerm q 6 j x = 0 := by
  let y := (β q).hom x
  have h := lowerTruncation_range_iff_sectionClass_zero X (K q) 6 0 (K_flasque q) y
  change y ∈ (G.map (T q).mor₁).hom.range ↔ sectionCohomologyToSheafSection X (K q).obj 6 W ((c q).hom y) = 0 at h
  have hc := ConcreteCategory.congr_hom (injectiveToRelativeClass_square q) x
  let z := (e q).hom.hom.app (op W)
  let ev := DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W
  let : IsIso z := show IsIso (ev.map (e q).hom) from inferInstance
  have hzero : z (relativeClassToSections X (Z q) 6 x) = 0 ↔ relativeClassToSections X (Z q) 6 x = 0 := by
    rw [← z.hom.map_zero]
    exact (ConcreteCategory.bijective_of_isIso z).injective.eq_iff
  change sectionCohomologyToSheafSection X (K q).obj 6 W ((c q).hom y) = z (relativeClassToSections X (Z q) 6 x) at hc
  rw [h,hc,hzero,relativeSixClass_zero_iff_points q hJ]

private theorem lowerInclusion_mono (q : CubicPlaneParameter) : Mono (G.map (T q).mor₁) := by
  let V₀ := (DerivedCategory.Plus.Q (C := A X)).obj (K q)
  let hT := t.triangleLEGT_distinguished 5 V₀
  let : (T q).obj₃.IsGE 6 := t.isGE_truncGT_obj V₀ 5 6 (by decide)
  let : (P.obj (T q).obj₃).IsGE 6 := rightDerivedFunctorPlus_isGE_of_isGE Γ (T q).obj₃ 6
  let T' := rightDerivedMapTriangle Γ (T q)
  have hT' : T' ∈ distTriang _ := rightDerivedMapTriangle_distinguished Γ (T q) hT
  have hz : IsZero ((DerivedCategory.homologyFunctor Ab 5).obj T'.obj₃) :=
    DerivedCategory.Plus.isZero_homology_of_isGE (P.obj (T q).obj₃) 6 5 (by decide)
  exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T' hT' 5 6 (by decide)).mpr
    (hz.eq_of_src _ _)

/-- The moving cubic's joint ordinary relative point kernel. -/
def cubicFamilyOrdinaryPointKernel (q : CubicPlaneParameter) : Submodule ℚ (V q) :=
  (LinearMap.pi fun j => (cubicFamilyRelativePointGerm q 6 j).hom).ker

private theorem lowerSupportToRelative_mem_iff (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2))
    (x : V q) : x ∈ (cubicFamilyLowerSupportToRelative q 6 5).hom.range ↔ x ∈ cubicFamilyOrdinaryPointKernel q := by
  have he : (β q).hom x ∈ (G.map (T q).mor₁).hom.range ↔ x ∈ cubicFamilyOrdinaryPointKernel q := by
    rw [cubicFamilyLowerSupport_range_iff_pointGerms q hJ]
    constructor
    · intro hz
      exact LinearMap.mem_ker.mpr (funext hz)
    · intro hz j
      exact congrFun (LinearMap.mem_ker.mp hz) j
  rw [← he]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y,?_⟩
    change (β q).inv (G.map (T q).mor₁ y) = x at hy
    exact (Iso.inv_hom_id_apply (β q) (G.map (T q).mor₁ y)).symm.trans (congrArg (β q).hom hy)
  · rintro ⟨y,hy⟩
    refine ⟨y,?_⟩
    change (G.map (T q).mor₁) y = (β q).hom x at hy
    change (β q).inv (G.map (T q).mor₁ y) = x
    rw [hy]
    exact Iso.hom_inv_id_apply (β q) (show UQ.obj (V q) from x)

/-- The moving lower support maps isomorphically onto the joint kernel
in native ordinary relative singular cohomology. -/
def cubicFamilyLowerSupportOrdinaryKernelIso (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2)) :
    G.obj (T q).obj₁ ≅ UQ.obj (ModuleCat.of ℚ (cubicFamilyOrdinaryPointKernel q)) := by
  let p := cubicFamilyLowerSupportToRelative q 6 5
  have hi : Function.Injective p := (ConcreteCategory.bijective_of_isIso (β q).inv).injective.comp
    ((AddCommGrpCat.mono_iff_injective (G.map (T q).mor₁)).mp (lowerInclusion_mono q))
  let r : G.obj (T q).obj₁ →+ (cubicFamilyOrdinaryPointKernel q).toAddSubgroup :=
    p.hom.codRestrict _ (fun y => (lowerSupportToRelative_mem_iff q hJ (p y)).mp ⟨y,rfl⟩)
  have hr : Function.Bijective r := by
    constructor
    · intro y z h
      exact hi (congrArg Subtype.val h)
    · intro x
      obtain ⟨y,hy⟩ := (lowerSupportToRelative_mem_iff q hJ x.val).mpr x.property
      exact ⟨y,Subtype.ext hy⟩
  exact (AddEquiv.ofBijective r hr).toAddCommGrpIso

theorem cubicFamilyLowerSupportOrdinaryKernelIso_deck (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2))
    (x : G.obj (T q).obj₁) :
    ((cubicFamilyLowerSupportOrdinaryKernelIso q hJ).hom (cubicFamilyLowerSupportDeck q 6 5 x)).val =
      cubicFamilyRelativeDeck q 6 ((cubicFamilyLowerSupportOrdinaryKernelIso q hJ).hom x).val :=
  ConcreteCategory.congr_hom (cubicFamilyLowerSupportToRelative_deck q 6 5) x

#print axioms cubicFamilyLowerSupport_range_iff_pointGerms
#print axioms cubicFamilyLowerSupportOrdinaryKernelIso_deck

end

end MumfordUpstream.CubicAmbientTopology
