import MumfordUpstream.ComplexConstantBettiNaturality

/-! The open term of ordinary localization reads the ordinary Betti
class of any homeomorphic presentation of the complement. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.AdditiveOpenGlobalRectangle MumfordUpstream.ComplexLocalizationAbsoluteSource
open MumfordUpstream.OpenPushforwardGlobalReadout
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance localizationHomeoSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance localizationHomeoGroupDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance localizationHomeoSectionsAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩

private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev K (X : TopCat.{0}) := (Q X).obj
  (MumfordUpstream.PositiveCochainDerivedDirectImage.positiveComplex
    ((CochainComplex.single₀ (A X)).obj (complexSupportConstant X)))
private abbrev S {Y : TopCat.{0}} (U : Opens Y) := (Opens.toTopCat Y).obj U

variable {X Y : TopCat.{0}} [MetrizableSpace X] [LocallyPathConnectedSpace X]
  [StronglyLocallyContractibleSpace X] (U : Opens Y)
  [MetrizableSpace (S U)] [LocallyPathConnectedSpace (S U)] [StronglyLocallyContractibleSpace (S U)]

private abbrev B₀ (n : ℕ) := complexBettiToLocalizationOpen Y U n
private abbrev γ := ordinaryLocalizationOpenGlobalIso Y U

private theorem localizationOpen_inv_standard (n : ℕ) :
    (B₀ U n).inv ≫ UC.map (Functor.singularCohomologyPullback C (Opens.inclusionTopIso (S U)).inv n) =
      (H (n : ℤ)).map (γ U).hom ≫ (G (S U) ⋙ H (n : ℤ)).map (constantEmbeddingChange (S U)).inv ≫
        (complexBettiToPositiveConstant (S U) n).inv := by
  let F := G (S U) ⋙ H (n : ℤ)
  let e := F.mapIso (constantEmbeddingChange (S U))
  let l := F.mapIso (MumfordUpstream.ComplexAbsoluteInjectiveBetti.complexConstantDerivedLocallyConstantIso (S U))
  let b := (complexBettiToLocallyConstant (S U) n).inv
  let t := UC.map (Functor.singularCohomologyPullback C (Opens.inclusionTopIso (S U)).inv n)
  change (((H (n : ℤ)).map (γ U).hom ≫ l.hom) ≫ b) ≫ t =
    (H (n : ℤ)).map (γ U).hom ≫ e.inv ≫ (((e.hom ≫ l.hom) ≫ b) ≫ t)
  simp only [Category.assoc,e.inv_hom_id_assoc]

private theorem positiveConstantHomeomorphism_inv (e : X ≅ S U) (n : ℕ) :
    (H (n : ℤ)).map ((@asIso _ _ _ _ (additiveGlobalConstantPullback e.hom)
      (additiveGlobalConstantPullback_isIso e)).inv) ≫
      (complexBettiToPositiveConstant (S U) n).inv =
    (complexBettiToPositiveConstant X n).inv ≫ UC.map (Functor.singularCohomologyPullback C e.inv n) := by
  let p := (H (n : ℤ)).mapIso (@asIso _ _ _ _ (additiveGlobalConstantPullback e.hom)
    (additiveGlobalConstantPullback_isIso e))
  let bX := complexBettiToPositiveConstant X n
  let bS := complexBettiToPositiveConstant (S U) n
  let a := UC.map (Functor.singularCohomologyPullback C e.hom n)
  let b := UC.map (Functor.singularCohomologyPullback C e.inv n)
  have hn₀ := complexBettiToPositiveConstant_naturality X e.hom n
  have hn : bS.hom ≫ p.hom = a ≫ bX.hom := hn₀
  have hba : b ≫ a = 𝟙 _ := by
    change UC.map (Functor.singularCohomologyPullback C e.inv n) ≫
      UC.map (Functor.singularCohomologyPullback C e.hom n) = _
    rw [← UC.map_comp,← Functor.singularCohomologyPullback_comp,e.hom_inv_id,
      Functor.singularCohomologyPullback_id,UC.map_id]
  change p.inv ≫ bS.inv = bX.inv ≫ b
  apply (cancel_mono (bS.hom ≫ p.hom)).mp
  calc
    _ = 𝟙 _ := (bS ≪≫ p).inv_hom_id
    _ = (bX.inv ≫ b) ≫ (bS.hom ≫ p.hom) := by
      rw [hn]
      simp only [Category.assoc,← Category.assoc b,hba,Category.id_comp]
      exact bX.inv_hom_id.symm

private theorem globalRestrictionThroughHomeomorphism_homology
    (e : X ≅ S U) (j : X ⟶ Y) (hj : j = e.hom ≫ U.inclusion') (n : ℕ) :
    (G Y ⋙ H (n : ℤ)).map (derivedRestrictionThroughHomeomorphism U e j hj).hom ≫
        (H (n : ℤ)).map (γ U).hom =
      (H (n : ℤ)).map ((additiveDerivedSections_pushforwardIso j).hom.app (K X)) ≫
        (H (n : ℤ)).map ((@asIso _ _ _ _ (additiveGlobalConstantPullback e.hom)
          (additiveGlobalConstantPullback_isIso e)).inv) ≫
        (G (S U) ⋙ H (n : ℤ)).map (constantEmbeddingChange (S U)).hom := by
  let h := H (n : ℤ)
  have he := congrArg h.map (globalRestrictionThroughHomeomorphism U e j hj)
  simp only [h.map_comp] at he
  exact he

set_option maxHeartbeats 4800000 in
theorem ordinaryLocalizationOpen_readout_homeomorphism
    (e : X ≅ S U) (j : X ⟶ Y) (hj : j = e.hom ≫ U.inclusion') (n : ℕ) :
    (G Y ⋙ H (n : ℤ)).map (derivedRestrictionThroughHomeomorphism U e j hj).hom ≫ (B₀ U n).inv ≫
        UC.map (Functor.singularCohomologyPullback C (Opens.inclusionTopIso (S U)).inv n) =
      (H (n : ℤ)).map ((additiveDerivedSections_pushforwardIso j).hom.app (K X)) ≫
        (complexBettiToPositiveConstant X n).inv ≫
        UC.map (Functor.singularCohomologyPullback C e.inv n) := by
  let H₀ := H (n : ℤ)
  let F := G (S U) ⋙ H₀
  let bX := complexBettiToPositiveConstant X n
  let bS := complexBettiToPositiveConstant (S U) n
  let q := @asIso _ _ _ _ (additiveGlobalConstantPullback e.hom) (additiveGlobalConstantPullback_isIso e)
  let p := H₀.mapIso q
  let t := F.mapIso (constantEmbeddingChange (S U))
  let a := (additiveDerivedSections_pushforwardIso j).hom.app (K X)
  let u := UC.map (Functor.singularCohomologyPullback C e.inv n)
  have hp : p.inv ≫ bS.inv = bX.inv ≫ u := positiveConstantHomeomorphism_inv U e n
  have h₀ : (G Y ⋙ H₀).map (derivedRestrictionThroughHomeomorphism U e j hj).hom ≫ H₀.map (γ U).hom =
      H₀.map a ≫ p.inv ≫ t.hom := by
    exact globalRestrictionThroughHomeomorphism_homology U e j hj n
  let m := (G Y ⋙ H₀).map (derivedRestrictionThroughHomeomorphism U e j hj).hom
  let z := (H (n : ℤ)).map (γ U).hom
  let b := (B₀ U n).inv
  let v := UC.map (Functor.singularCohomologyPullback C (Opens.inclusionTopIso (S U)).inv n)
  have hz : b ≫ v = z ≫ t.inv ≫ bS.inv := localizationOpen_inv_standard U n
  change m ≫ b ≫ v = H₀.map a ≫ bX.inv ≫ u
  calc
    _ = m ≫ (z ≫ t.inv ≫ bS.inv) := congrArg (m ≫ ·) hz
    _ = (m ≫ z) ≫ t.inv ≫ bS.inv := (Category.assoc _ _ _).symm
    _ = (H₀.map a ≫ p.inv ≫ t.hom) ≫ t.inv ≫ bS.inv := congrArg (· ≫ t.inv ≫ bS.inv) h₀
    _ = _ := by simp only [Category.assoc,t.hom_inv_id_assoc,hp]

#print axioms ordinaryLocalizationOpen_readout_homeomorphism

end
end MumfordUpstream.ComplexSupportInjective
