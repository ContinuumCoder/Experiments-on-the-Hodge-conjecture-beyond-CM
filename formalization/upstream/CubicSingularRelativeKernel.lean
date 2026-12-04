import MumfordUpstream.CubicRelativeSectionBridge
import MumfordUpstream.FlasqueSectionTruncation

/-! # Intrinsic intersection cohomology and the actual relative singular germ kernel -/

namespace MumfordUpstream.CubicSingularRelativeKernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Opposite
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicSupportDeligneComparison MumfordUpstream.CubicRelativeSupportNormalization
open MumfordUpstream.CubicRelativeSectionBridge MumfordUpstream.CubicRelativePointSigns
open MumfordUpstream.CubicRelativeGermVanishing MumfordUpstream.CubicDivisorLocalOrientation
open MumfordUpstream.FlasqueSectionTruncation MumfordUpstream.CubicSupportBetti
open MumfordUpstream.AmbientBettiComparison MumfordUpstream.DerivedHomologicalFunctor
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev X := ambientTop
private abbrev V := ambientComplement
private abbrev Ab := AddCommGrpCat.{0}
private abbrev QMod := ModuleCat.{0} ℚ
private abbrev UQ : QMod ⥤ Ab := forget₂ _ _
private abbrev ASh (T : TopCat.{0}) := T.Sheaf Ab
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
private abbrev J : CochainComplex.Plus (ASh X) := ⟨I, ⟨0, inferInstance⟩⟩
private abbrev K := (DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V).mapCochainComplexPlus.obj J
private abbrev L := compactCubicAdditiveSupportModel

local instance sheafDerived (T : TopCat.{0}) : HasDerivedCategory (ASh T) := HasDerivedCategory.standard _
local instance additiveDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance ΓPreservesFiniteLimits : PreservesFiniteLimits Γ := by
  let : Γ.IsRightAdjoint :=
    (constantSheafAdj (Opens.grothendieckTopology X) Ab (isTerminalTop : IsTerminal (⊤ : Opens X))).isRightAdjoint
  infer_instance

private abbrev t := DerivedCategory.Plus.TStructure.t (C := ASh X)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev R := Γ.rightDerivedFunctorPlus
private abbrev G := R ⋙ H 6
private abbrev T := (t.triangleLEGT 5).obj L
private abbrev IH := rationalIntersectionCohomology compactWitnessRegularInclusion
  compactWitnessRegularInclusion_isOpenEmbedding 4 4
private abbrev Rel := relativeSingularCohomology (ModuleCat.of ℚ ℚ) X V 6
private abbrev deck : X ⟶ X := (TopCat.isoOfHomeo (X := X) (Y := X) ambientSignHomeomorphism).hom
private abbrev deck_mapsTo : Set.MapsTo deck (V : Set X) (V : Set X) :=
  fun x hx => (ambientComplementSignHomeomorphism ⟨x, hx⟩).property

local instance K_bound : K.obj.IsStrictlyGE 0 := by
  change CochainComplex.IsStrictlyGE (((DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V).mapHomologicalComplex (.up ℤ)).obj I) 0
  infer_instance

private theorem K_flasque (n : ℤ) : (K.obj.X n).IsFlasque := by
  let : (I.X n).IsFlasque := InjectiveFlasque.TopCat.injective_isFlasque X _
  exact FlasqueSections.TopCat.Sheaf.sheafSectionsSupportedOutside_isFlasque X V (I.X n)

private abbrev c := sectionComparison X K 6 0 K_flasque
private abbrev β := c ≪≫ compactCubicInjectiveSectionBettiIso 6

/-- The kernel of the two actual relative singular cohomology germs. -/
def compactCubicRelativeGermKernel : Submodule ℚ Rel :=
  (LinearMap.pi fun i : Fin 2 => (compactRelativePointGerm i 6).hom).ker

/-- The actual relative singular deck pullback preserves the two-point germ kernel. -/
theorem compactCubicRelativeGermKernel_deck {r : Rel} (h : r ∈ compactCubicRelativeGermKernel) :
    relativeSingularCohomologyMap (ModuleCat.of ℚ ℚ) deck deck_mapsTo 6 r ∈ compactCubicRelativeGermKernel := by
  have hx : ∀ i : Fin 2, compactRelativePointGerm i 6 r = 0 :=
    fun i => congrFun (LinearMap.mem_ker.mp h) i
  apply LinearMap.mem_ker.mpr
  funext i
  have s := ConcreteCategory.congr_hom (compactRelativePointGerm_deck_square i 6) r
  change compactRelativePointDeck i 6 (compactRelativePointGerm i 6 r) =
    compactRelativePointGerm i 6 (relativeSingularCohomologyMap (ModuleCat.of ℚ ℚ) deck deck_mapsTo 6 r) at s
  exact s.symm.trans ((congrArg (compactRelativePointDeck i 6) (hx i)).trans (map_zero _))

private theorem relGermKernel_iff (v : G.obj L) :
    v ∈ (G.map T.mor₁).hom.range ↔ β.hom v ∈ compactCubicRelativeGermKernel := by
  have h := lowerTruncation_range_iff_sectionClass_zero X K 6 0 K_flasque v
  change v ∈ (G.map T.mor₁).hom.range ↔
    sectionCohomologyToSheafSection X K.obj 6 ⊤ (c.hom v) = 0 at h
  rw [h]
  let a := (ambientSupportedCohomologySheafIso 6).hom.hom.app (op (⊤ : Opens X))
  let b := UQ.map (globalRelativeClass 6)
  have h₁ : IsIso a := by
    let E := DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X (⊤ : Opens X)
    change IsIso (E.map (ambientSupportedCohomologySheafIso 6).hom)
    infer_instance
  have e := ConcreteCategory.congr_hom (compactCubicInjectiveRelativeSection_square 6) (c.hom v)
  change a (sectionCohomologyToSheafSection X K.obj 6 ⊤ (c.hom v)) = b (β.hom v) at e
  let r : Rel := β.hom v
  have h₂ : b (β.hom v) = 0 ↔ r ∈ compactCubicRelativeGermKernel := by
    change globalRelativeClass 6 r = 0 ↔ _
    rw [compactRelativeSixClass_zero_iff_points, compactCubicRelativeGermKernel, LinearMap.mem_ker]
    constructor
    · intro h
      funext i
      exact h i
    · intro h i
      exact congrFun h i
  apply Iff.trans _ h₂
  rw [← e, ← a.hom.map_zero]
  exact (ConcreteCategory.bijective_of_isIso a).injective.eq_iff.symm

private theorem lowerInclusion_mono : Mono (G.map T.mor₁) := by
  let hT := t.triangleLEGT_distinguished 5 L
  have : T.obj₃.IsGE 6 := t.isGE_truncGT_obj L 5 6 (by decide)
  let : (R.obj T.obj₃).IsGE 6 := rightDerivedFunctorPlus_isGE_of_isGE Γ T.obj₃ 6
  let z := DerivedCategory.Plus.isZero_homology_of_isGE (R.obj T.obj₃) 6 5 (by decide)
  let T' := rightDerivedMapTriangle Γ T
  have hT' : T' ∈ distTriang _ := rightDerivedMapTriangle_distinguished Γ T hT
  have hz : IsZero ((DerivedCategory.homologyFunctor Ab 5).obj T'.obj₃) := z
  exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T' hT' 5 6 (by decide)).mpr
    (hz.eq_of_src _ _)

/-- The intrinsic rational intersection cohomology of the compact cubic identifies
with the kernel of the two relative singular-cohomology germ maps. -/
def compactCubicIH4RelativeGermKernelEquiv : IH ≃ₗ[ℚ] compactCubicRelativeGermKernel := by
  let a : UQ.obj IH ≅ G.obj T.obj₁ := compactCubicModelHypercohomologyDeligneIso.symm
  let i := G.map T.mor₁
  let g : G.obj T.obj₁ →+ compactCubicRelativeGermKernel :=
    (i ≫ β.hom).hom.codRestrict _ (fun x => (relGermKernel_iff (i x)).mp ⟨x, rfl⟩)
  have hi := (AddCommGrpCat.mono_iff_injective i).mp lowerInclusion_mono
  have hb := ConcreteCategory.bijective_of_isIso β.hom
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      exact hi (hb.injective (congrArg Subtype.val h))
    · intro y
      let r : UQ.obj Rel := y.val
      let x := β.inv r
      have hx : β.hom x = r := Iso.inv_hom_id_apply β r
      have hy : β.hom x ∈ compactCubicRelativeGermKernel := by
        rw [hx]
        exact y.property
      obtain ⟨s, hs⟩ := (relGermKernel_iff x).mpr hy
      refine ⟨s, Subtype.ext ?_⟩
      exact (congrArg (β.hom ·) hs).trans hx
  let b : G.obj T.obj₁ ≅ UQ.obj (ModuleCat.of ℚ compactCubicRelativeGermKernel) :=
    (AddEquiv.ofBijective g hg).toAddCommGrpIso
  exact (rationalIsoOfAdditiveIso (a ≪≫ b)).toLinearEquiv

#print axioms compactCubicIH4RelativeGermKernelEquiv
#print axioms compactCubicRelativeGermKernel_deck

end

end MumfordUpstream.CubicSingularRelativeKernel
