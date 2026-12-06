import MumfordUpstream.AdditiveGlobalPushforwardComposition
import MumfordUpstream.ComplexLocalizationAbsoluteSource
import MumfordUpstream.ComplexOpenSingularBetti
import MumfordUpstream.LastTermHypercohomologyPushforward

/-! Absolute Betti pullback for the actual additive complex constants
used in the ordinary localization triangle. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex Opposite
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.AdditiveOpenGlobalRectangle MumfordUpstream.ComplexOpenSingularBetti
open MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.RelativeSupportPullback
open MumfordUpstream.ComplexAbsoluteInjectiveBetti MumfordUpstream.FlasqueSectionTruncation
open MumfordUpstream.LastTermHypercohomologyPushforward MumfordUpstream.DerivedPushforwardCoefficient
open MumfordUpstream.CubicSupportBetti
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
local instance complexConstantNaturalityDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance complexConstantNaturalityCoefficientDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance complexConstantNaturalitySectionsAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance complexConstantNaturalityPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance complexConstantNaturalityPushInjective {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).PreservesInjectiveObjects :=
  MumfordUpstream.ZariskiLowDegreeLeray.sheafPushforward_preservesInjectiveObjects f

private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev B (X : TopCat.{0}) (n : ℤ) := G X ⋙ H n
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev E := ComplexShape.embeddingUpNat
private abbrev K := complexSingularAbsoluteComplex
private abbrev C₀ := complexSingularConstantComplex
private abbrev a := complexSingularAugmentation
private abbrev T (X : TopCat.{0}) := TopCat.of (⊤ : Opens X)
private abbrev R {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlus
private abbrev PC {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).mapCochainComplexPlus
private abbrev η {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlusUnit

private def cochainPush {X Y : TopCat.{0}} (f : X ⟶ Y) : K Y ⟶ (PC f).obj (K X) :=
  ⟨singularRestriction f⟩
private abbrev SD {X Y : TopCat.{0}} (f : X ⟶ Y) := (Q Y).map (cochainPush f) ≫ (η f).app (K X)
private abbrev θ {X Y : TopCat.{0}} (f : X ⟶ Y) := additiveDerivedSections_pushforwardIso f
private abbrev SDΓ {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  (G Y).map (SD f) ≫ (θ f).hom.app ((Q X).obj (K X))

private theorem singularDerived_constant_square {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Q Y).map (a Y) ≫ SD f =
      derivedComplexConstantRestrictionNatEmbedding f ≫ (R f).map ((Q X).map (a X)) := by
  let c : C₀ Y ⟶ (PC f).obj (C₀ X) :=
    ⟨extendMap (complexConstantRestrictionNat f) E ≫
      (mapExtendCanonicalIso (P f) ((CochainComplex.single₀ (A X)).obj (complexSupportConstant X)) E).inv⟩
  have ha : a Y ≫ cochainPush f = c ≫ (PC f).map (a X) := by
    apply (CochainComplex.Plus.ι (A Y)).map_injective
    let p := complexSingularAugmentationNat X
    let r := mapExtendCanonicalIso (P f) ((CochainComplex.single₀ (A X)).obj (complexSupportConstant X)) E
    let s := mapExtendCanonicalIso (P f) (complexSingularAbsoluteNatComplex X) E
    have h : r.inv ≫ ((P f).mapHomologicalComplex (.up ℤ)).map (extendMap p E) =
        extendMap (((P f).mapHomologicalComplex (.up ℕ)).map p) E ≫ s.inv :=
      (OAI.Algebra.Homology.MapExtendNaturality.HomologicalComplex.mapExtendCanonicalIso_inv_naturality
        (P f) p E).symm
    change extendMap (complexSingularAugmentationNat Y) E ≫
        (extendMap (complexSingularPullbackNat f) E ≫ s.inv) =
      (extendMap (complexConstantRestrictionNat f) E ≫ r.inv) ≫
        ((P f).mapHomologicalComplex (.up ℤ)).map (extendMap p E)
    rw [Category.assoc, h, ← Category.assoc, ← Category.assoc, ← extendMap_comp, ← extendMap_comp,
      singularPullbackNat_augments]
  change (Q Y).map (a Y) ≫ (Q Y).map (cochainPush f) ≫ (η f).app (K X) = _
  rw [← (Q Y).map_comp_assoc,ha,(Q Y).map_comp,Category.assoc]
  have hn := (η f).naturality (a X)
  change (Q Y).map ((PC f).map (a X)) ≫ (η f).app (K X) =
    (η f).app (C₀ X) ≫ (R f).map ((Q X).map (a X)) at hn
  rw [hn,← Category.assoc]
  rfl

private theorem singularDerived_top_sections {X Y : TopCat.{0}} (f : X ⟶ Y)
    [MetrizableSpace X] [MetrizableSpace Y] (n : ℕ) :
    let Z := (H (n : ℤ))
    let s (V : TopCat.{0}) [MetrizableSpace V] :=
      sectionComparison V (K V) (n : ℤ) 0 (absoluteAdditiveSingularComplex_isFlasque V ℂ)
    Z.map (SDΓ f) ≫ (s X).hom =
      (s Y).hom ≫ homologyMap (((Γ Y).mapCochainComplexPlus.map (cochainPush f)).hom) (n : ℤ) := by
  intro Z s
  let u := (Γ Y).rightDerivedFunctorPlusUnit.app (K Y)
  let v := (Γ X).rightDerivedFunctorPlusUnit.app (K X)
  let e : P f ⋙ Γ Y ≅ Γ X := Iso.refl _
  have hθ : (derivedPushSectionsIso (P f) (Γ Y) (Γ X) e).hom = (θ f).hom := by
    simp only [e,derivedPushSectionsIso,Iso.trans_hom,Iso.symm_hom,
      MumfordUpstream.DerivedExactCoefficientGlobalSquare.rightDerivedNatIso_refl_hom,
      Category.comp_id,additiveDerivedSections_pushforwardIso]
  have hn := hypercohomologyAlongPushforward_unit (P f) (Γ Y) (Γ X) e (n : ℤ) (cochainPush f)
  have h : Z.map u ≫ Z.map (SDΓ f) =
      Z.map ((DerivedCategory.Plus.Q (C := Ab)).map ((Γ Y).mapCochainComplexPlus.map (cochainPush f)) ≫ v) := by
    unfold hypercohomologyAlongPushforward globalCochainAlongPushforward at hn
    rw [hθ] at hn
    exact hn
  let : IsIso u := globalUnit_isIso_of_flasque (K Y) 0 (absoluteAdditiveSingularComplex_isFlasque Y ℂ)
  let : IsIso v := globalUnit_isIso_of_flasque (K X) 0 (absoluteAdditiveSingularComplex_isFlasque X ℂ)
  apply (cancel_epi (Z.map u)).mp
  rw [← Category.assoc,h,Z.map_comp,Category.assoc]
  let t := (DerivedCategory.homologyFunctorFactors Ab (n : ℤ)).hom
  change Z.map ((DerivedCategory.Plus.Q (C := Ab)).map ((Γ Y).mapCochainComplexPlus.map (cochainPush f))) ≫
      Z.map v ≫ Z.map (inv v) ≫ t.app _ =
    Z.map u ≫ (Z.map (inv u) ≫ t.app _) ≫ _
  simp only [Category.assoc, ← Z.map_comp_assoc, IsIso.hom_inv_id, Z.map_id,Category.id_comp]
  exact t.naturality (((Γ Y).mapCochainComplexPlus.map (cochainPush f)).hom)

private theorem complexBettiToSingular_pullback {X Y : TopCat.{0}} (f : X ⟶ Y)
    [MetrizableSpace X] [MetrizableSpace Y] (n : ℕ) :
    let f₀ := inverseImageOpenMap f (⊤ : Opens Y)
    (complexBettiToAdditiveSingular Y n).hom ≫ (H (n : ℤ)).map (SDΓ f) =
      UC.map (Functor.singularCohomologyPullback C f₀ n) ≫ (complexBettiToAdditiveSingular X n).hom := by
  intro f₀
  let s := sectionComparison X (K X) (n : ℤ) 0 (absoluteAdditiveSingularComplex_isFlasque X ℂ)
  let s' := sectionComparison Y (K Y) (n : ℤ) 0 (absoluteAdditiveSingularComplex_isFlasque Y ℂ)
  have hX : (complexBettiToAdditiveSingular X n).hom ≫ s.hom =
      (complexSingularExtendCohomologyIso (T X) n).hom ≫
        homologyMap (complexOpenCochainReadout X ⊤) (n : ℤ) :=
    complexBettiToAdditiveSingular_sections X n
  have hY : (complexBettiToAdditiveSingular Y n).hom ≫ s'.hom =
      (complexSingularExtendCohomologyIso (T Y) n).hom ≫
        homologyMap (complexOpenCochainReadout Y ⊤) (n : ℤ) :=
    complexBettiToAdditiveSingular_sections Y n
  have hS : (H (n : ℤ)).map (SDΓ f) ≫ s.hom =
      s'.hom ≫ homologyMap (((Γ Y).mapCochainComplexPlus.map (cochainPush f)).hom) (n : ℤ) :=
    singularDerived_top_sections f n
  let y := extendMap ((UC.mapHomologicalComplex (.up ℕ)).map (Functor.singularPullback C f₀)) E
  have hn : UC.map (Functor.singularCohomologyPullback C f₀ n) ≫
      (complexSingularExtendCohomologyIso (T X) n).hom =
    (complexSingularExtendCohomologyIso (T Y) n).hom ≫ homologyMap y (n : ℤ) :=
    complexSingularExtendCohomologyIso_natural f₀ n
  apply (cancel_mono s.hom).mp
  simp only [Category.assoc]
  rw [hS,reassoc_of% hY,hX, reassoc_of% hn]
  let m := ((Γ Y).mapCochainComplexPlus.map (cochainPush f)).hom
  have h : complexOpenCochainReadout Y ⊤ ≫ m = y ≫ complexOpenCochainReadout X ⊤ :=
    complexOpenCochainReadout_pullback f ⊤
  change (complexSingularExtendCohomologyIso (T Y) n).hom ≫
      homologyMap (complexOpenCochainReadout Y ⊤) (n : ℤ) ≫ homologyMap m (n : ℤ) =
    (complexSingularExtendCohomologyIso (T Y) n).hom ≫ homologyMap y (n : ℤ) ≫
      homologyMap (complexOpenCochainReadout X ⊤) (n : ℤ)
  exact congrArg ((complexSingularExtendCohomologyIso (T Y) n).hom ≫ ·)
    ((homologyMap_comp _ _ _).symm.trans
      ((congrArg (fun u => homologyMap u (n : ℤ)) h).trans (homologyMap_comp _ _ _)))

#print axioms complexBettiToSingular_pullback

variable (X : TopCat.{0}) [MetrizableSpace X] [LocallyPathConnectedSpace X]
  [StronglyLocallyContractibleSpace X]

private abbrev SC (X : TopCat.{0}) :=
  ((Q X).obj (MumfordUpstream.PositiveCochainDerivedDirectImage.positiveComplex
    ((CochainComplex.single₀ (A X)).obj (complexSupportConstant X))))

private abbrev V (X : TopCat.{0}) (n : ℕ) := UC.obj (Basic.singularCohomology C X n)

private def topBetti (X : TopCat.{0}) (n : ℕ) : V X n ≅ V (T X) n :=
  UC.mapIso ((Functor.singularCohomologyFunctor C n).mapIso (Opens.inclusionTopIso X).op)

/-- The ordinary Betti class of a space, read in the positive complex
of its standard additive constants. -/
def complexBettiToPositiveConstant (n : ℕ) : V X n ≅ (B X n).obj (SC X) :=
  topBetti X n ≪≫ complexBettiToLocallyConstant X n ≪≫
    (B X n).mapIso (complexConstantDerivedLocallyConstantIso X).symm ≪≫
    (B X n).mapIso (constantEmbeddingChange X).symm

private abbrev Aug (X : TopCat.{0}) := (constantEmbeddingChange X).hom ≫ (Q X).map (a X)

private theorem complexBettiToPositiveConstant_aug (n : ℕ) :
    (complexBettiToPositiveConstant X n).hom ≫ (B X n).map (Aug X) =
      (topBetti X n).hom ≫ (complexBettiToAdditiveSingular X n).hom := by
  let I : CochainComplex.Plus (A X) :=
    ⟨complexConstantInjectiveComplex X,⟨0,complexConstantInjectiveComplex_isStrictlyGE X⟩⟩
  let j : K X ⟶ I := ⟨complexSingularToInjective X⟩
  let u : C₀ X ⟶ I := ⟨constantAugmentation X⟩
  let F := B X n
  let S := (Q X).map j
  let : IsIso S := Localization.inverts (Q X) (CochainComplex.Plus.quasiIso (A X)) j
    (show QuasiIso j.hom from inferInstanceAs (QuasiIso (complexSingularToInjective X)))
  have hAu : a X ≫ j = u := by
    apply (CochainComplex.Plus.ι (A X)).map_injective
    exact complexSingularToInjective_augments X
  have h := complexLocallyConstantBetti_injective X n
  change (complexBettiToLocallyConstant X n).hom ≫ F.map (complexConstantDerivedLocallyConstantIso X).inv ≫
      F.map ((Q X).map u) = (complexBettiToAdditiveSingular X n).hom ≫ F.map S at h
  apply (cancel_mono (F.map S)).mp
  let c := F.mapIso (constantEmbeddingChange X)
  change ((topBetti X n).hom ≫ (complexBettiToLocallyConstant X n).hom ≫
      F.map (complexConstantDerivedLocallyConstantIso X).inv ≫ c.inv) ≫
        F.map ((constantEmbeddingChange X).hom ≫ (Q X).map (a X)) ≫ F.map S = _
  rw [F.map_comp]
  change _ = ((topBetti X n).hom ≫ (complexBettiToAdditiveSingular X n).hom) ≫ F.map S
  simp only [Category.assoc]
  have hc : c.inv ≫ F.map (constantEmbeddingChange X).hom ≫ F.map ((Q X).map (a X)) ≫ F.map S =
      F.map ((Q X).map u) := by
    rw [show F.map (constantEmbeddingChange X).hom = c.hom from rfl,c.inv_hom_id_assoc,
      ← F.map_comp,← (Q X).map_comp,hAu]
  rw [hc]
  exact congrArg ((topBetti X n).hom ≫ ·) h

variable {Y : TopCat.{0}} [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
  [StronglyLocallyContractibleSpace Y]

private theorem globalConstantSingular_square (f : X ⟶ Y) :
    (G Y).map (Aug Y) ≫ SDΓ f = additiveGlobalConstantPullback f ≫ (G X).map (Aug X) := by
  let c := derivedComplexConstantRestriction f
  let eX := (constantEmbeddingChange X).hom
  let eY := (constantEmbeddingChange Y).hom
  let aY := (Q Y).map (a Y)
  let aX := (Q X).map (a X)
  let v := (θ f).hom
  have h := singularDerived_constant_square f
  have hn := derivedComplexConstantRestriction_to_natEmbedding f
  have h₁ : (G Y).map ((R f).map (eX ≫ aX)) ≫ v.app ((Q X).obj (K X)) =
      v.app (SC X) ≫ (G X).map (eX ≫ aX) := v.naturality (eX ≫ aX)
  change (G Y).map (eY ≫ aY) ≫ ((G Y).map (SD f) ≫ v.app ((Q X).obj (K X))) =
    ((G Y).map c ≫ v.app (SC X)) ≫ (G X).map (eX ≫ aX)
  rw [Category.assoc,← h₁,← (G Y).map_comp_assoc,← (G Y).map_comp_assoc]
  apply congrArg (fun x => (G Y).map x ≫ v.app ((Q X).obj (K X)))
  change (eY ≫ aY) ≫ SD f = c ≫ (R f).map (eX ≫ aX)
  rw [Category.assoc,h,(R f).map_comp,← Category.assoc c,hn,Category.assoc]

/-- The positive-constant comparison sends geometric restriction to
ordinary Betti pullback. -/
theorem complexBettiToPositiveConstant_naturality (f : X ⟶ Y) (n : ℕ) :
    (complexBettiToPositiveConstant Y n).hom ≫ (H (n : ℤ)).map (additiveGlobalConstantPullback f) =
      UC.map (Functor.singularCohomologyPullback C f n) ≫ (complexBettiToPositiveConstant X n).hom := by
  let h := H (n : ℤ)
  let aX := (B X n).map (Aug X)
  let aY := (B Y n).map (Aug Y)
  let : IsIso ((Q X).map (a X)) := complexSingularAugmentation_isIso X
  let : IsIso aX := by
    change IsIso ((B X n).map ((constantEmbeddingChange X).hom ≫ (Q X).map (a X)))
    infer_instance
  have hg : h.map (additiveGlobalConstantPullback f) ≫ aX = aY ≫ h.map (SDΓ f) := by
    change h.map (additiveGlobalConstantPullback f) ≫ h.map ((G X).map (Aug X)) =
      h.map ((G Y).map (Aug Y)) ≫ h.map (SDΓ f)
    rw [← h.map_comp,← h.map_comp,globalConstantSingular_square]
  let f₀ := inverseImageOpenMap f (⊤ : Opens Y)
  have ht : (Opens.inclusionTopIso X).hom ≫ f = f₀ ≫ (Opens.inclusionTopIso Y).hom := by
    apply TopCat.hom_ext
    exact ContinuousMap.ext (fun _ => rfl)
  have hp : UC.map (Functor.singularCohomologyPullback C f n) ≫ (topBetti X n).hom =
      (topBetti Y n).hom ≫ UC.map (Functor.singularCohomologyPullback C f₀ n) := by
    change UC.map (Functor.singularCohomologyPullback C f n) ≫
        UC.map (Functor.singularCohomologyPullback C (Opens.inclusionTopIso X).hom n) =
      UC.map (Functor.singularCohomologyPullback C (Opens.inclusionTopIso Y).hom n) ≫
        UC.map (Functor.singularCohomologyPullback C f₀ n)
    rw [← UC.map_comp,← UC.map_comp,← Functor.singularCohomologyPullback_comp,
      ← Functor.singularCohomologyPullback_comp,ht]
  apply (cancel_mono aX).mp
  simp only [Category.assoc]
  have hX : (complexBettiToPositiveConstant X n).hom ≫ aX =
      (topBetti X n).hom ≫ (complexBettiToAdditiveSingular X n).hom :=
    complexBettiToPositiveConstant_aug X n
  have hY : (complexBettiToPositiveConstant Y n).hom ≫ aY =
      (topBetti Y n).hom ≫ (complexBettiToAdditiveSingular Y n).hom :=
    complexBettiToPositiveConstant_aug Y n
  rw [hg,reassoc_of% hY,hX,complexBettiToSingular_pullback,reassoc_of% hp]

#print axioms complexBettiToPositiveConstant_naturality

end
end MumfordUpstream.ComplexSupportInjective
