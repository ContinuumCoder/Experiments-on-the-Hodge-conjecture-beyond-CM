import MumfordUpstream.CubicGeometricSupportBetti
import MumfordUpstream.CubicGeometricSupportTruncation
import MumfordUpstream.CubicSingularRelativeKernel
import MumfordUpstream.CubicOrientedDeligneComparison

/-! # The germ kernel with the geometric normalization of the ambient support action -/

namespace MumfordUpstream.CubicGeometricRelativeKernel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set HomologicalComplex
open CategoryTheory.Pretriangulated
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientSeparation MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.CubicInjectiveOrientationDeck
open MumfordUpstream.CubicRelativePointSigns MumfordUpstream.CubicRelativeGermVanishing
open MumfordUpstream.CubicGeometricSupportBetti MumfordUpstream.CubicGeometricSupportTruncation
open MumfordUpstream.CubicSingularRelativeKernel MumfordUpstream.FlasqueSectionTruncation
open MumfordUpstream.CubicSupportDeligneComparison MumfordUpstream.CubicSupportBetti
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.InvariantOpenRelativeBettiDeck
open MumfordUpstream.SupportedSingularCohomologySheaf MumfordUpstream.SupportedSingularDeckSections
open MumfordUpstream.SectionCohomologyNaturality MumfordUpstream.DerivedHomologicalFunctor
open MumfordUpstream.AdditiveGlobalDeck MumfordUpstream.CubicOrientedDeligneComparison
open MumfordUpstream.InvariantOpenDerivedSupportBetti
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.AmbientBettiComparison
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev X := ambientTop
private abbrev O := ambientComplement
private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev A (T : TopCat.{0}) := T.Sheaf Ab
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev K : CochainComplex.Plus (A X) := ⟨supportedInjectiveComplex X O, ⟨0, inferInstance⟩⟩
private abbrev A' := compactCubicAdditiveSupportModel
private abbrev S := supportedSingularComplex X O
private abbrev f := SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X compactAmbient_contractibleOpenBasis O

local instance aDerived (T : TopCat.{0}) : HasDerivedCategory (A T) := HasDerivedCategory.standard _
local instance abDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance pushforwardAdditive {Y Z : TopCat.{0}} (g : Y ⟶ Z) :
    (TopCat.Sheaf.pushforward Ab g).Additive where
  map_add := by intros; rfl
local instance : T2Space X := compactAmbient_t2Space
local instance : ∀ V : Opens X, ParacompactSpace V := compactAmbient_open_paracompact
local instance : PreservesFiniteLimits Γ := by
  let : Γ.IsRightAdjoint :=
    (constantSheafAdj (Opens.grothendieckTopology X) Ab (isTerminalTop : IsTerminal (⊤ : Opens X))).isRightAdjoint
  infer_instance

private abbrev P := Γ.rightDerivedFunctorPlus
private abbrev t := DerivedCategory.Plus.TStructure.t (C := A X)
private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 6
private abbrev G := P ⋙ H
private abbrev T := (t.triangleLEGT 5).obj A'
private abbrev V := relativeSingularCohomology Q X (O : Set X) 6
private abbrev W := (⊤ : Opens X)
private abbrev β := compactRelativeBettiToDerivedSupportIso 6

private theorem K_flasque (n : ℤ) : (K.obj.X n).IsFlasque := by
  let I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
  let : (I.X n).IsFlasque := InjectiveFlasque.TopCat.injective_isFlasque X _
  exact FlasqueSections.TopCat.Sheaf.sheafSectionsSupportedOutside_isFlasque X O (I.X n)

private abbrev c := sectionComparison X K 6 0 K_flasque
private abbrev e := compactRelativeToSupportedInjectiveCohomologySheafIso 6

private theorem injectiveToRelativeClass_square :
    (β.hom ≫ c.hom) ≫ sectionCohomologyToSheafSection X K.obj 6 W =
      UQ.map (globalRelativeClass 6) ≫ e.hom.hom.app (op W) := by
  let z := (HomologicalComplex.homologyFunctor C (.up ℕ) 6).mapIso
    (relativeCochainPresheafTopIso Q X (O : Set X))
  let a := (extendedRelativeBettiToSupportedSectionsIso X O W 6).hom
  let b := (relativeBettiToSupportedCohomologySheafIso X compactAmbient_open_paracompact O 6).hom.hom.app (op W)
  let u := UQ.map ((divisorSheafificationUnit 6).app (op W))
  let d := homologyMap (((Γ.mapHomologicalComplex (.up ℤ))).map f) 6
  let p := (homologyMap f 6).hom.app (op W)
  let s := sectionCohomologyToSheafSection X S 6 W
  let k := sectionCohomologyToSheafSection X K.obj 6 W
  have ha : u ≫ b = a ≫ s := relativeBettiToSupportedCohomologySheafIso_unit
    X compactAmbient_open_paracompact O 6 W
  have hp : d ≫ k = s ≫ p := sectionCohomologyToSheafSection_naturality X f 6 W
  have he : e.hom.hom.app (op W) = b ≫ p := rfl
  have hβ : β.hom ≫ c.hom = UQ.map z.inv ≫ a ≫ d := by
    exact relativeBettiDerivedSupportIso_hom_section X O 6 compactAmbient_contractibleOpenBasis
  change (β.hom ≫ c.hom) ≫ k = UQ.map (z.inv ≫ (divisorSheafificationUnit 6).app (op W)) ≫ e.hom.hom.app (op W)
  calc
    _ = UQ.map z.inv ≫ a ≫ (d ≫ k) := by rw [hβ]; simp only [Category.assoc]
    _ = UQ.map z.inv ≫ (a ≫ s) ≫ p := by rw [hp]; simp only [Category.assoc]
    _ = UQ.map z.inv ≫ u ≫ (b ≫ p) := by rw [← ha]; simp only [Category.assoc]
    _ = _ := by
      rw [he, UQ.map_comp]
      exact (Category.assoc _ _ _).symm

/-- The canonical relative Betti comparison carries the range of the
geometric lower support inclusion to the kernel of both actual point germs. -/
theorem compactGeometricRelativeKernel_iff (x : V) :
    β.hom x ∈ (G.map T.mor₁).hom.range ↔ x ∈ compactCubicRelativeGermKernel := by
  let y := β.hom x
  have h := lowerTruncation_range_iff_sectionClass_zero X K 6 0 K_flasque y
  change y ∈ (G.map T.mor₁).hom.range ↔
    sectionCohomologyToSheafSection X K.obj 6 W (c.hom y) = 0 at h
  have hclass := ConcreteCategory.congr_hom injectiveToRelativeClass_square x
  let z := e.hom.hom.app (op W)
  let Ev := DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W
  let : IsIso z := show IsIso (Ev.map e.hom) from inferInstance
  have hzero : z (globalRelativeClass 6 x) = 0 ↔ globalRelativeClass 6 x = 0 := by
    rw [← z.hom.map_zero]
    exact (ConcreteCategory.bijective_of_isIso z).injective.eq_iff
  change sectionCohomologyToSheafSection X K.obj 6 W (c.hom y) = z (globalRelativeClass 6 x) at hclass
  rw [h, hclass, hzero, compactRelativeSixClass_zero_iff_points, compactCubicRelativeGermKernel, LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    exact h i
  · intro h i
    exact congrFun h i

private theorem lowerInclusion_mono : Mono (G.map T.mor₁) := by
  let hT := t.triangleLEGT_distinguished 5 A'
  have : T.obj₃.IsGE 6 := t.isGE_truncGT_obj A' 5 6 (by decide)
  let : (P.obj T.obj₃).IsGE 6 := rightDerivedFunctorPlus_isGE_of_isGE Γ T.obj₃ 6
  let z := DerivedCategory.Plus.isZero_homology_of_isGE (P.obj T.obj₃) 6 5 (by decide)
  let T' := rightDerivedMapTriangle Γ T
  have hT' : T' ∈ distTriang _ := rightDerivedMapTriangle_distinguished Γ T hT
  have hz : IsZero ((DerivedCategory.homologyFunctor Ab 5).obj T'.obj₃) := z
  exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T' hT' 5 6 (by decide)).mpr
    (hz.eq_of_src _ _)

private abbrev GermKernel := UQ.obj (ModuleCat.of ℚ compactCubicRelativeGermKernel)

private def rangeRestrictionIso {A B : Ab} (p : A ⟶ B) (K : AddSubgroup B)
    (hi : Function.Injective p) (h : ∀ y : B, y ∈ p.hom.range ↔ y ∈ K) :
    A ≅ AddCommGrpCat.of K := by
  let q : A →+ K := p.hom.codRestrict K (fun x => (h (p x)).mp ⟨x, rfl⟩)
  have hq : Function.Bijective q := by
    constructor
    · intro x y e
      exact hi (congrArg Subtype.val e)
    · intro y
      obtain ⟨x, hx⟩ := (h y.val).mpr y.property
      exact ⟨x, Subtype.ext hx⟩
  exact (AddEquiv.ofBijective q hq).toAddCommGrpIso

private theorem rangeRestrictionIso_apply_val {A B : Ab} (p : A ⟶ B) (K : AddSubgroup B)
    (hi : Function.Injective p) (h : ∀ y : B, y ∈ p.hom.range ↔ y ∈ K) (x : A) :
    ((rangeRestrictionIso p K hi h).hom x).val = p x := rfl

private abbrev lowerRelativeMap := G.map T.mor₁ ≫ β.inv

private theorem lowerRelativeMap_injective : Function.Injective lowerRelativeMap :=
  (ConcreteCategory.bijective_of_isIso β.inv).injective.comp
    ((AddCommGrpCat.mono_iff_injective (G.map T.mor₁)).mp lowerInclusion_mono)

private theorem lowerRelativeMap_range (y : UQ.obj V) :
    y ∈ lowerRelativeMap.hom.range ↔ y ∈ compactCubicRelativeGermKernel.toAddSubgroup := by
  change y ∈ lowerRelativeMap.hom.range ↔ (show V from y) ∈ compactCubicRelativeGermKernel
  rw [← compactGeometricRelativeKernel_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change β.inv ((G.map T.mor₁) x) = y at hx
    exact (Iso.inv_hom_id_apply β ((G.map T.mor₁) x)).symm.trans (congrArg β.hom hx)
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change (G.map T.mor₁) x = β.hom y at hx
    change β.inv ((G.map T.mor₁) x) = y
    exact (congrArg β.inv hx).trans (Iso.hom_inv_id_apply β y)

/-- The normalized lower support model gives the exact two-point relative kernel. -/
def compactGeometricLowerSupportKernelIso : G.obj T.obj₁ ≅ GermKernel :=
  rangeRestrictionIso lowerRelativeMap compactCubicRelativeGermKernel.toAddSubgroup
    lowerRelativeMap_injective lowerRelativeMap_range

/-- The inclusion of the germ kernel into relative Betti cohomology is the
global map of the native lower supported complex. -/
theorem compactGeometricLowerSupportKernelIso_apply_val (x : G.obj T.obj₁) :
    (compactGeometricLowerSupportKernelIso.hom x).val = lowerRelativeMap x :=
  rangeRestrictionIso_apply_val lowerRelativeMap _ lowerRelativeMap_injective lowerRelativeMap_range x

private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev hO : MapsTo E.hom (O : Set X) (O : Set X) :=
  fun x hx => (ambientComplementSignHomeomorphism ⟨x, hx⟩).property
private abbrev r := relativeSingularCohomologyMap Q E.hom hO 6

/-- The geometric deck action on hypercohomology of the lower supported complex. -/
def compactGeometricLowerSupportDeck : G.obj T.obj₁ ⟶ G.obj T.obj₁ :=
  H.map (P.map (compactGeometricSupportTruncationDeck 5).hom ≫
    (additiveDerivedGlobalPushforwardIso E).hom.app T.obj₁)

private theorem lowerSupportDeck_square :
    compactGeometricLowerSupportDeck ≫ G.map T.mor₁ =
      G.map T.mor₁ ≫ compactGeometricDerivedSupportDeck 6 := by
  let a := (compactGeometricSupportTruncationDeck 5).hom
  let d := MumfordUpstream.CubicAdditiveSupportDeck.compactAdditiveSupportedDeckIso.hom
  let s := additiveDerivedGlobalPushforwardIso E
  let i := T.mor₁
  let F := (TopCat.Sheaf.pushforward Ab E.hom).rightDerivedFunctorPlus
  have ha : a ≫ F.map i = i ≫ d := compactGeometricSupportTruncationDeck_square 5
  have h₁ : s.hom.app T.obj₁ ≫ P.map i = P.map (F.map i) ≫ s.hom.app T.obj₂ :=
    (s.hom.naturality i).symm
  have hr : (P.map a ≫ s.hom.app T.obj₁) ≫ P.map i =
      P.map i ≫ (P.map d ≫ s.hom.app T.obj₂) := by
    calc
      _ = P.map a ≫ (s.hom.app T.obj₁ ≫ P.map i) := Category.assoc _ _ _
      _ = P.map (a ≫ F.map i) ≫ s.hom.app T.obj₂ := by rw [h₁, P.map_comp, Category.assoc]
      _ = _ := by rw [ha, P.map_comp, Category.assoc]
  exact (H.map_comp _ _).symm.trans ((congrArg H.map hr).trans (H.map_comp _ _))

/-- The geometric lower-support comparison intertwines the real deck maps
on the supported model and on the actual relative germ kernel. -/
theorem compactGeometricLowerSupportKernelIso_deck (x : G.obj T.obj₁) :
    (compactGeometricLowerSupportKernelIso.hom (compactGeometricLowerSupportDeck x)).val =
      r ((compactGeometricLowerSupportKernelIso.hom x).val) := by
  let i := G.map T.mor₁
  let p := i ≫ β.inv
  let d := compactGeometricDerivedSupportDeck 6
  let u := UQ.map r
  have hb : β.inv ≫ u = d ≫ β.inv := by
    have h := compactRelativeBettiToDerivedSupportIso_deck 6
    apply (cancel_mono β.hom).mp
    rw [Category.assoc, h, β.inv_hom_id_assoc, Category.assoc, β.inv_hom_id, Category.comp_id]
  have hc : compactGeometricLowerSupportDeck ≫ p = p ≫ u := by
    change compactGeometricLowerSupportDeck ≫ (i ≫ β.inv) = (i ≫ β.inv) ≫ u
    rw [← Category.assoc, lowerSupportDeck_square, Category.assoc, ← hb, ← Category.assoc]
  rw [compactGeometricLowerSupportKernelIso_apply_val, compactGeometricLowerSupportKernelIso_apply_val]
  exact ConcreteCategory.congr_hom hc x

/-- The underlying rational groups identify through the same normalized
orientation and actual two-point support germ maps. -/
def compactGeometricallyOrientedIH4KernelEquiv : compactWitnessIH4 ≃ₗ[ℚ] compactCubicRelativeGermKernel :=
  (rationalIsoOfAdditiveIso (compactCubicOrientedModelHypercohomologyDeligneIso.symm ≪≫
    compactGeometricLowerSupportKernelIso)).toLinearEquiv

#print axioms compactGeometricRelativeKernel_iff
#print axioms compactGeometricLowerSupportKernelIso_deck
#print axioms compactGeometricallyOrientedIH4KernelEquiv

end

end MumfordUpstream.CubicGeometricRelativeKernel
