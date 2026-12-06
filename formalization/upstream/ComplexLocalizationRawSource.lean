import MumfordUpstream.ComplexOpenSingularBetti
import MumfordUpstream.ComplexLocalizationAbsoluteSource

/-! The absolute Betti class of the actual complement gives the raw
input to the ordinary injective localization connecting map. -/

namespace MumfordUpstream.ComplexLocalizationRawSource

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.ComplexLocalizationAbsoluteSource MumfordUpstream.ComplexOpenSingularBetti
open MumfordUpstream.FlasqueSectionTruncation MumfordUpstream.RelativeBettiDerivedOpenRestriction
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev A (T : TopCat.{0}) := T.Sheaf Ab
private abbrev Γ (T : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
private abbrev E := ComplexShape.embeddingUpNat
local instance rawSourceAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance rawSourceSheafDerived (T : TopCat.{0}) : HasDerivedCategory (A T) := HasDerivedCategory.standard _
local instance rawSourceΓAdd (T : TopCat.{0}) : (Γ T).Additive := ⟨by intros; rfl⟩
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev G (T : TopCat.{0}) := (Γ T).rightDerivedFunctorPlus
private abbrev B (T : TopCat.{0}) (n : ℤ) := G T ⋙ H n
private abbrev Q (T : TopCat.{0}) := DerivedCategory.Plus.Q (C := A T)
private abbrev S {T : TopCat.{0}} (U : Opens T) := (Opens.toTopCat T).obj U
private abbrev R (T : TopCat.{0}) (U : Opens T) := openRestrictionPushforward T U
local instance rawSourceRestrictionAdd (T : TopCat.{0}) (U : Opens T) : (R T U).Additive := ⟨by intros; rfl⟩
local instance rawSourcePushAdd {T : TopCat.{0}} (U : Opens T) : (TopCat.Sheaf.pushforward Ab U.inclusion').Additive :=
  ⟨by intros; rfl⟩

private abbrev I (T : TopCat.{0}) : CochainComplex.Plus (A T) :=
  ⟨complexConstantInjectiveComplex T, ⟨0, complexConstantInjectiveComplex_isStrictlyGE T⟩⟩
private abbrev J (T : TopCat.{0}) (U : Opens T) := restrictedAmbientOpenComplex T U
private abbrev L (T : TopCat.{0}) (U : Opens T) := directImageOpenInjectiveComplex T U
private abbrev c (T : TopCat.{0}) (U : Opens T) : J T U ⟶ L T U :=
  ⟨ambientRestrictionDirectImageComparison T U⟩

private theorem jBound (T : TopCat.{0}) (U : Opens T) : (J T U).obj.IsStrictlyGE 0 := by
  change CochainComplex.IsStrictlyGE (((R T U).mapHomologicalComplex (.up ℤ)).obj (I T).obj) 0
  infer_instance

private theorem lBound (T : TopCat.{0}) (U : Opens T) : (L T U).obj.IsStrictlyGE 0 := by
  change CochainComplex.IsStrictlyGE (((TopCat.Sheaf.pushforward Ab U.inclusion').mapHomologicalComplex (.up ℤ)).obj
    (I (S U)).obj) 0
  infer_instance

private theorem ambientToOpenSections_isIso (T : TopCat.{0}) (U : Opens T) (n : ℤ) :
    IsIso (homologyMap (((Γ T).mapCochainComplexPlus.map (c T U)).hom) n) := by
  let J₀ := J T U
  let L₀ := L T U
  let : J₀.obj.IsStrictlyGE 0 := jBound T U
  let : L₀.obj.IsStrictlyGE 0 := lBound T U
  let a := (B T n).map ((Q T).map (c T U))
  let r := sectionComparison T J₀ n 0 (restrictedAmbientOpenComplex_flasque T U)
  let s := sectionComparison T L₀ n 0 (directImageOpenInjectiveComplex_flasque T U)
  let b := homologyMap (((Γ T).mapCochainComplexPlus.map (c T U)).hom) n
  let : IsIso ((Q T).map (c T U)) :=
    Localization.inverts (Q T) (CochainComplex.Plus.quasiIso _) (c T U)
      (ambientRestrictionDirectImageComparison_quasiIso T U)
  have h : a ≫ s.hom = r.hom ≫ b := flasqueSectionComparison_naturality (c T U) n 0
    (restrictedAmbientOpenComplex_flasque T U) (directImageOpenInjectiveComplex_flasque T U)
  let : IsIso a := Functor.map_isIso (B T n) ((Q T).map (c T U))
  let : IsIso (r.hom ≫ b) := by rw [← h]; infer_instance
  exact IsIso.of_isIso_comp_left r.hom b

set_option maxHeartbeats 4200000 in
/-- The derived and raw sources of the ordinary localization connecting
use the same complex Betti cochain class on the complement. -/
theorem complexBettiToLocalizationOpen_raw (T : TopCat.{0}) [MetrizableSpace T]
    [StronglyLocallyContractibleSpace T] (U : Opens T)
    [LocallyPathConnectedSpace (S U)] [StronglyLocallyContractibleSpace (S U)] [MetrizableSpace (S U)]
    (n : ℕ) :
    let Y := S U
    let i₀ := (UC.map (Functor.singularCohomologyPullback C (Opens.inclusionTopIso Y).hom n))
    let e₀ := (B T n).map (additiveLocalizationArrowIso T U).inv.right
    let r := @sectionComparison T (J T U) (n : ℤ) 0 (jBound T U) (restrictedAmbientOpenComplex_flasque T U)
    let A₀ := (NatIso.mapHomologicalComplex (openRestrictedGlobalSectionsIso T U) (.up ℤ)).app
      (complexSingularAbsoluteComplex T).obj
    let a₀ := homologyMap (((Γ T).mapHomologicalComplex (.up ℤ)).map
      (((R T U).mapHomologicalComplex (.up ℤ)).map (complexSingularToInjective T))) (n : ℤ)
    i₀ ≫ (complexBettiToLocalizationOpen T U n).hom ≫ e₀ ≫ r.hom =
      (complexSingularExtendCohomologyIso Y n).hom ≫ homologyMap (complexOpenCochainReadout T U) (n : ℤ) ≫
        homologyMap A₀.inv (n : ℤ) ≫ a₀ := by
  intro Y i₀ e₀ r A₀ a₀
  let b := homologyMap (((Γ T).mapCochainComplexPlus.map (c T U)).hom) (n : ℤ)
  let : IsIso b := ambientToOpenSections_isIso T U n
  let p := complexBettiToLocalizationOpen T U n
  let q : absoluteAdditiveSingularComplex Y ℂ ⟶ I Y := ⟨complexSingularToInjective Y⟩
  let J₀ := absoluteAdditiveSingularComplex Y ℂ
  let : J₀.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE ((complexSingularAbsoluteNatComplex Y).extend E) 0
    infer_instance
  let hJ := absoluteAdditiveSingularComplex_isFlasque Y ℂ
  let hI (i : ℤ) : ((I Y).obj.X i).IsFlasque :=
    @InjectiveFlasque.TopCat.injective_isFlasque Y ((I Y).obj.X i) (complexConstantInjectiveComplex_injective Y i)
  let : (I Y).obj.IsStrictlyGE 0 := complexConstantInjectiveComplex_isStrictlyGE Y
  let s := sectionComparison Y (I Y) (n : ℤ) 0 hI
  let u := sectionComparison Y J₀ (n : ℤ) 0 hJ
  let v := homologyMap (((Γ Y).mapCochainComplexPlus.map q).hom) (n : ℤ)
  let z := complexBettiToAdditiveSingular Y n
  let β := complexSingularExtendCohomologyIso (TopCat.of (⊤ : Opens Y)) n
  let β₀ := complexSingularExtendCohomologyIso Y n
  let j₀ := (Opens.inclusionTopIso Y).hom
  let d := homologyMap (extendMap (((UC).mapHomologicalComplex (.up ℕ)).map (Functor.singularPullback C j₀)) E) (n : ℤ)
  let q₀ := homologyMap (complexOpenCochainReadout Y ⊤) (n : ℤ)
  have h₀ : p.hom ≫ e₀ ≫ r.hom ≫ b = z.hom ≫ (B Y n).map ((Q Y).map q) ≫ s.hom :=
    complexBettiToLocalizationOpen_injective T U n
  have h₁ : (B Y n).map ((Q Y).map q) ≫ s.hom = u.hom ≫ v :=
    flasqueSectionComparison_naturality q (n : ℤ) 0 hJ hI
  have h₂ : z.hom ≫ u.hom = β.hom ≫ q₀ := complexBettiToAdditiveSingular_sections Y n
  have h₃ : i₀ ≫ β.hom = β₀.hom ≫ d := complexSingularExtendCohomologyIso_natural j₀ n
  have h₄ : homologyMap (complexOpenCochainReadout T U) (n : ℤ) ≫ homologyMap A₀.inv (n : ℤ) ≫ a₀ ≫ b =
      d ≫ q₀ ≫ v := ambientOpenCochainComparison_top T U n
  apply (cancel_mono b).mp
  simp only [Category.assoc]
  rw [h₀,h₁,reassoc_of% h₂,reassoc_of% h₃,h₄]

#print axioms complexBettiToLocalizationOpen_raw

end
end MumfordUpstream.ComplexLocalizationRawSource
