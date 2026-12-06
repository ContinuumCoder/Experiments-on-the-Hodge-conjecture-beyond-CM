import MumfordUpstream.RationalAdditiveSupportReadout
import MumfordUpstream.SingularSupportCoefficientDerived
import MumfordUpstream.RelativeBettiInjectiveRestriction
import MumfordUpstream.InvariantOpenDerivedSupportBetti
import MumfordUpstream.CochainExtensionComposition
import MumfordUpstream.RelativeSupportedCochainPresheaf
import MumfordUpstream.RelativeBettiDerivedOpenRestriction

/-! The rational coefficient model and the normalized ambient injective
model have the same readout on the actual relative cochains. -/

namespace MumfordUpstream.RelativeSheafRationalComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open MumfordUpstream.CochainExtensionComposition
open MumfordUpstream.DerivedCochainSheafificationReadout
open MumfordUpstream.SupportedSingularCohomologySheaf MumfordUpstream.SupportedInjectiveCohomologyDeck
open MumfordUpstream.SupportedSingularDeckSections MumfordUpstream.RelativeBettiInjectiveRestriction
open MumfordUpstream.SupportedSingularBettiPullback MumfordUpstream.SupportedSingularCoefficientComparison
open MumfordUpstream.FlasqueSectionTruncation MumfordUpstream.RelativeBettiDerivedOpenRestriction
open MumfordUpstream.InvariantOpenDerivedSupportBetti
open OAI.AlgebraicTopology.Singular
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev e := ComplexShape.embeddingUpNat
private abbrev c := ComplexShape.up ℕ
private abbrev z := ComplexShape.up ℤ
private abbrev L (X : TopCat.{0}) (O : Opens X) := sheafSectionsSupportedOutside X O
private abbrev C (X : TopCat.{0}) := SheafCochain.singularCochainSheafComplex ℚ X
private abbrev Y (X : TopCat.{0}) (O : Opens X) := additiveSingularSupport X O ℚ
private abbrev Z (X : TopCat.{0}) (O : Opens X) := supportedSingularComplex X O
private abbrev Ev (X : TopCat.{0}) (W : Opens X) := supportEvaluation X W

local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) (O : Opens X) : (L X O).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).mp
    simp [L,sheafSectionsSupportedOutside,Preadditive.add_comp,Preadditive.comp_add]

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev K₀ (X : TopCat.{0}) (O : Opens X) : CochainComplex.Plus (A X) :=
  ⟨(Y X O).extend e,⟨0,inferInstance⟩⟩
private abbrev K₁ (X : TopCat.{0}) (O : Opens X) : CochainComplex.Plus (A X) :=
  ⟨Z X O,⟨0,inferInstance⟩⟩
private abbrev I (X : TopCat.{0}) (O : Opens X) : CochainComplex.Plus (A X) :=
  ⟨supportedInjectiveComplex X O,⟨0,inferInstance⟩⟩

private def singularComparison (X : TopCat.{0}) (O : Opens X) : K₀ X O ≅ K₁ X O :=
  (CochainComplex.Plus.ι (A X)).preimageIso
    ((e.extendFunctor (A X)).mapIso (rationalAdditiveSupportIso X O) ≪≫ (mapExtendCanonicalIso (L X O) (C X) e).symm)

/-- The rational supported model factors through the pinned additive
singular model and its actual injective lift. -/
def rationalDerivedSingularSupportToInjective (X : TopCat.{0}) [T2Space X]
    [∀ V : Opens X, ParacompactSpace V]
    (hX : ContractibleNeighborhoodBasis X) (O : Opens X) :
    derivedSingularSupport ℚ X O ≅ (Q X).obj (I X O) := by
  let f : K₁ X O ⟶ I X O := ⟨SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X hX O⟩
  have hf : QuasiIso f.hom := SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex_quasiIso X hX O
  exact (Q X).mapIso (singularComparison X O) ≪≫
    (@asIso _ _ _ _ ((Q X).map f) (Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) f hf))

private abbrev injectiveLift (X : TopCat.{0}) (hX : ContractibleNeighborhoodBasis X) (O : Opens X) :=
  SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X hX O

/-- The rational relative cochains of each open in the actual ambient
supported injective complex. -/
def relativeCochainsToRationalInjectivePresheaf (X : TopCat.{0}) (hX : ContractibleNeighborhoodBasis X)
    (O : Opens X) : relativeAdditiveCochainPresheaf X O ℚ ⟶ sectionComplexPresheaf (I X O).obj :=
  relativeCochainToSupportedPresheaf X O ℚ ≫
    sectionComplexPresheafMap (singularComparison X O).hom.hom ≫
    sectionComplexPresheafMap (injectiveLift X hX O)

theorem relativeCochainsToRationalInjectivePresheaf_quasiIso (X : TopCat.{0})
    [MetrizableSpace X] [∀ V : Opens X, ParacompactSpace V] (hX : ContractibleNeighborhoodBasis X)
    (O W : Opens X) :
    QuasiIso ((relativeCochainsToRationalInjectivePresheaf X hX O).app (op W)) := by
  let E := (Ev X W).mapHomologicalComplex z
  let f := E.map (injectiveLift X hX O)
  let : QuasiIso f := ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap f n).mpr
    (SingularFlasqueOn.Singular.supportedSingularInjectiveHomologyIso X hX O W n).isIso_hom⟩
  let g := (relativeCochainToSupportedPresheaf X O ℚ).app (op W)
  let : QuasiIso g := relativeCochainToSupportedPresheaf_quasiIso X O ℚ W
  change QuasiIso (g ≫ E.map (singularComparison X O).hom.hom ≫ f)
  infer_instance

private theorem rationalSingularComparison_section (X : TopCat.{0}) (O W : Opens X) :
    ((Ev X W).mapHomologicalComplex z).map (singularComparison X O).hom.hom ≫
        (mapExtendCanonicalIso (L X O ⋙ Ev X W) (C X) e).hom =
      (mapExtendCanonicalIso (Ev X W) (Y X O) e).hom ≫
        extendMap (((Ev X W).mapHomologicalComplex c).map (rationalAdditiveSupportIso X O).hom) e := by
  let L₀ := L X O
  let F := Ev X W
  let f := rationalAdditiveSupportIso X O
  let u := mapExtendCanonicalIso L₀ (C X) e
  let v := mapExtendCanonicalIso F ((L₀.mapHomologicalComplex c).obj (C X)) e
  let w := (mapExtendCanonicalIso F (Y X O) e).hom
  let d := F.mapHomologicalComplex z
  have h : (mapExtendCanonicalIso (L₀ ⋙ F) (C X) e).hom = d.map u.hom ≫ v.hom :=
    mapExtendCanonicalIso_comp L₀ F (C X)
  have hn := mapExtendCanonicalIso_naturality F (Y X O) e f.hom
  have hs : (singularComparison X O).hom.hom = extendMap f.hom e ≫ u.inv :=
    (CochainComplex.Plus.ι (A X)).map_preimage _
  rw [hs,h,d.map_comp,Category.assoc,Iso.inv_hom_id_map_assoc]
  exact hn

private abbrev Qₘ := ModuleCat.of ℚ ℚ
private abbrev UQ : ModuleCat.{0} ℚ ⥤ Ab := forget₂ _ _
private abbrev raw (X : TopCat.{0}) (O W : Opens X) :=
  relativeSingularCochains Qₘ (TopCat.of W) (relativeOpenSubspace (O : Set X) W)
private abbrev graw (X : TopCat.{0}) (O W : Opens X) := (UQ.mapHomologicalComplex c).obj (raw X O W)

/-- Passing to the additive integer-indexed complex leaves the normalized
relative Betti readout in the ambient injective resolution unchanged. -/
theorem relativeCochainsToRationalInjectivePresheaf_Betti (X : TopCat.{0}) [T2Space X]
    [∀ W : Opens X, ParacompactSpace W] (hX : ContractibleNeighborhoodBasis X) (O W : Opens X) (n : ℕ) :
    ((raw X O W).sc n |>.mapHomologyIso UQ).inv ≫ ((graw X O W).extendHomologyIso e (j := n) rfl).inv ≫
      homologyMap ((relativeCochainsToRationalInjectivePresheaf X hX O).app (op W)) (n : ℤ) =
    (relativeBettiToInjectiveSectionsIsoOn hX O W n).hom := by
  let a := relativeToAdditiveSupport X O W ℚ
  let w := (UQ.mapHomologicalComplex c).map (SupportedRelativeMap.relativeToSupportedSheafSections Qₘ X O W) ≫
    (supportedSingularSectionCochainForgetIso X O W).hom
  let J := Ev X W
  let E := J.mapHomologicalComplex z
  let g : E.obj (K₁ X O).obj ⟶ E.obj (I X O).obj := E.map (injectiveLift X hX O)
  let b := E.map (singularComparison X O).hom.hom
  let s : (J.mapHomologicalComplex c).obj (Y X O) ⟶ ((L X O ⋙ J).mapHomologicalComplex c).obj (C X) :=
    (J.mapHomologicalComplex c).map (rationalAdditiveSupportIso X O).hom
  let A := mapExtendCanonicalIso J (Y X O) e
  let B := mapExtendCanonicalIso (L X O ⋙ J) (C X) e
  let v := ((graw X O W).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl)
  let t := ((((L X O ⋙ J).mapHomologicalComplex c).obj (C X)).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl)
  let u := ((raw X O W).sc n).mapHomologyIso UQ
  have hB : b ≫ B.hom = A.hom ≫ extendMap s e := rationalSingularComparison_section X O W
  have hB' : A.inv ≫ b = extendMap s e ≫ B.inv := by
    apply (cancel_mono B.hom).mp
    rw [Category.assoc,hB,A.inv_hom_id_assoc,Category.assoc,B.inv_hom_id]
    exact (Category.comp_id _).symm
  have ha : a ≫ s = w := rationalAdditiveSupportReadout X O W
  have hc : (relativeCochainsToRationalInjectivePresheaf X hX O).app (op W) = extendMap w e ≫ B.inv ≫ g := by
    change (extendMap a e ≫ A.inv) ≫ b ≫ g = _
    have hs : extendMap a e ≫ extendMap s e = extendMap w e :=
      ((e.extendFunctor Ab).map_comp a s).symm.trans (congrArg (e.extendFunctor Ab).map ha)
    rw [Category.assoc,reassoc_of% hB',← Category.assoc (extendMap a e),hs]
  have ht : homologyMap (extendMap w e) (n : ℤ) ≫ t.hom = v.hom ≫ homologyMap w n :=
    extendHomologyIso_hom_naturality w e (j := n) (j' := (n : ℤ)) rfl
  have hv : v.inv ≫ homologyMap (extendMap w e) (n : ℤ) = homologyMap w n ≫ t.inv := by
    apply (cancel_mono t.hom).mp
    rw [Category.assoc,ht,v.inv_hom_id_assoc,Category.assoc,t.inv_hom_id]
    exact (Category.comp_id _).symm
  change u.inv ≫ v.inv ≫ homologyMap _ (n : ℤ) =
    (u.inv ≫ homologyMap w n) ≫ (t.inv ≫ homologyMap B.inv (n : ℤ)) ≫ homologyMap g (n : ℤ)
  rw [hc,homologyMap_comp,homologyMap_comp,← Category.assoc (v.inv),hv]
  simp only [Category.assoc]

#print axioms rationalDerivedSingularSupportToInjective
#print axioms relativeCochainsToRationalInjectivePresheaf_quasiIso
#print axioms relativeCochainsToRationalInjectivePresheaf_Betti

private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance relativeRationalReadoutAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance relativeRationalReadoutGammaAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
private abbrev HΓ (X : TopCat.{0}) (n : ℕ) :=
  (Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)

/-- The relative rational Betti readouts in the two derived support
models agree, including the pullback to the top open. -/
theorem rationalDerivedSingularSupportToInjective_Betti (X : TopCat.{0}) [MetrizableSpace X]
    [∀ V : Opens X, ParacompactSpace V] (hX : ContractibleNeighborhoodBasis X) (O : Opens X) (n : ℕ) :
    (relativeBettiToDerivedSingularSupport X O ℚ n).hom ≫
      (HΓ X n).map (rationalDerivedSingularSupportToInjective X hX O).hom =
    UQ.map (relativeCohomologyPresheafTopIso Qₘ X (O : Set X) n).hom ≫
      (relativeBettiDerivedSupportIso X O n hX).hom := by
  let K := K₀ X O
  let J := I X O
  let b := (singularComparison X O).hom ≫ (show K₁ X O ⟶ J from ⟨injectiveLift X hX O⟩)
  let F := HΓ X n
  let k := relativeBettiToDerivedSingularSupport X O ℚ n
  let d := relativeBettiDerivedSupportIso X O n hX
  let f : ∀ m, (K.obj.X m).IsFlasque := fun m => FlasqueExtendNat.TopCat.extendNat_term_isFlasque
    (Y X O) (additiveSingularSupport_flasque X O ℚ) m
  let j : ∀ m, (J.obj.X m).IsFlasque := fun m => by
    let I₀ := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
    let : (I₀.X m).IsFlasque := InjectiveFlasque.TopCat.injective_isFlasque X (I₀.X m)
    exact FlasqueSections.TopCat.Sheaf.sheafSectionsSupportedOutside_isFlasque X O (I₀.X m)
  let w := sectionComparison X K (n : ℤ) 0 f
  let z := sectionComparison X J (n : ℤ) 0 j
  let u := (Γ X).mapCochainComplexPlus.map b
  let p := relativeCohomologyPresheafTopIso Qₘ X (O : Set X) n
  let a := relativeToAdditiveSupport X O ⊤ ℚ
  let M := ((Ev X ⊤).mapHomologicalComplex c).obj (Y X O)
  let v := (graw X O ⊤).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl
  let i := M.extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl
  let m := mapExtendCanonicalIso (Γ X) (Y X O) e
  let l := ((raw X O ⊤).sc n |>.mapHomologyIso UQ).inv
  have h₀ : (rationalDerivedSingularSupportToInjective X hX O).hom = (Q X).map b := by
    unfold rationalDerivedSingularSupportToInjective
    exact ((Q X).map_comp _ _).symm
  have h₁ : F.map ((Q X).map b) ≫ z.hom = w.hom ≫ homologyMap u.hom (n : ℤ) :=
    flasqueSectionComparison_naturality b (n : ℤ) 0 f j
  have h₂ : k.hom ≫ w.hom = l ≫ homologyMap a n ≫ i.inv ≫ homologyMap m.inv (n : ℤ) := by
    change ((l ≫ homologyMap a n) ≫ (w ≪≫ homologyMapIso m (n : ℤ) ≪≫ i).inv) ≫ w.hom = _
    simp only [Iso.trans_inv,Category.assoc,w.inv_hom_id,Category.comp_id]
    rfl
  have h₃ : homologyMap a n ≫ i.inv = v.inv ≫ homologyMap (extendMap a e) (n : ℤ) := by
    apply (cancel_mono i.hom).mp
    simp only [Category.assoc,i.inv_hom_id,Category.comp_id]
    have h : homologyMap (extendMap a e) (n : ℤ) ≫ i.hom = v.hom ≫ homologyMap a n :=
      extendHomologyIso_hom_naturality a e (j := n) (j' := (n : ℤ)) rfl
    rw [h,v.inv_hom_id_assoc]
    exact Category.comp_id _
  have h₄ : extendMap a e ≫ m.inv ≫ u.hom =
      (relativeCochainsToRationalInjectivePresheaf X hX O).app (op ⊤) := rfl
  have h₅ : d.hom ≫ z.hom =
      UQ.map p.inv ≫ (relativeBettiToInjectiveSectionsIsoOn hX O ⊤ n).hom :=
    relativeBettiDerivedSupportIso_hom_section X O n hX
  apply (cancel_mono z.hom).mp
  rw [h₀,Category.assoc,h₁,← Category.assoc,h₂]
  simp only [Category.assoc]
  let z₀ := homologyMap m.inv (n : ℤ) ≫ homologyMap u.hom (n : ℤ)
  have h₃' : homologyMap a n ≫ i.inv ≫ z₀ =
      v.inv ≫ homologyMap (extendMap a e) (n : ℤ) ≫ z₀ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z₀) h₃).trans (Category.assoc _ _ _))
  rw [h₃']
  have h₆ : homologyMap (extendMap a e) (n : ℤ) ≫ z₀ =
      homologyMap ((relativeCochainsToRationalInjectivePresheaf X hX O).app (op ⊤)) (n : ℤ) := by
    change homologyMap (extendMap a e) (n : ℤ) ≫ homologyMap m.inv (n : ℤ) ≫ homologyMap u.hom (n : ℤ) = _
    rw [← homologyMap_comp,← homologyMap_comp]
    exact congrArg (fun z => homologyMap z (n : ℤ)) ((Category.assoc _ _ _).symm.trans h₄)
  rw [h₆]
  have h := relativeCochainsToRationalInjectivePresheaf_Betti X hX O ⊤ n
  change l ≫ v.inv ≫ homologyMap ((relativeCochainsToRationalInjectivePresheaf X hX O).app (op ⊤)) (n : ℤ) =
    UQ.map p.hom ≫ d.hom ≫ z.hom
  rw [h,h₅]
  exact ((UQ.mapIso p).hom_inv_id_assoc _).symm

#print axioms rationalDerivedSingularSupportToInjective_Betti

end
end MumfordUpstream.RelativeSheafRationalComplex
