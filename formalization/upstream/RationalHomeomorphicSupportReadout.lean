import MumfordUpstream.RationalOpenSupportReadout
import MumfordUpstream.RelativeCochainsOnHomeomorphism
import MumfordUpstream.AdditiveGlobalDeck

/-! The normalized relative Betti readout is natural under a
homeomorphism of ambient pairs. -/

namespace MumfordUpstream.RelativeSheafRationalComplex

open CategoryTheory TopologicalSpace Opposite HomologicalComplex Set
open MumfordUpstream.AdditiveGlobalDeck MumfordUpstream.DerivedCochainSheafificationReadout
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.InvariantOpenDerivedSupportBetti
open MumfordUpstream.FlasqueSectionTruncation MumfordUpstream.RelativeBettiInjectiveRestriction
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Qₘ := ModuleCat.of ℚ ℚ
private abbrev UQ : ModuleCat.{0} ℚ ⥤ Ab := forget₂ _ _
private abbrev z := ComplexShape.up ℤ
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev I (X : TopCat.{0}) := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
local instance homeomorphicSupportSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) :=
  HasDerivedCategory.standard _
local instance homeomorphicSupportAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance homeomorphicSupportΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev G (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ H n
local instance homeomorphicSupportedSectionsAdd (X : TopCat.{0}) (O : Opens X) :
    (sheafSectionsSupportedOutside X O).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (Limits.kernel.ι _)).mp
    simp [sheafSectionsSupportedOutside,Preadditive.add_comp,Preadditive.comp_add]

private theorem supportBounded (X : TopCat.{0}) (O : Opens X) :
    CochainComplex.IsStrictlyGE (supportedInjectiveComplex X O) 0 := by
  let : (I X).IsStrictlyGE 0 := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE X
  change CochainComplex.IsStrictlyGE (((sheafSectionsSupportedOutside X O).mapHomologicalComplex z).obj (I X)) 0
  infer_instance
private abbrev S (X : TopCat.{0}) (O : Opens X) : CochainComplex.Plus (A X) :=
  ⟨supportedInjectiveComplex X O,⟨0,supportBounded X O⟩⟩
local instance homeomorphicSupportedBounded (X : TopCat.{0}) (O : Opens X) :
    (S X O).obj.IsStrictlyGE 0 := supportBounded X O
private theorem sFlasque (X : TopCat.{0}) (O : Opens X) (n : ℤ) : ((S X O).obj.X n).IsFlasque := by
  let : ((I X).X n).IsFlasque := InjectiveFlasque.TopCat.injective_isFlasque X _
  exact FlasqueSections.TopCat.Sheaf.sheafSectionsSupportedOutside_isFlasque X O _

variable {X Y : TopCat.{0}} (e : X ≅ Y) (O : Opens Y)

include e in
theorem contractibleNeighborhoodBasis_homeomorph (hX : ContractibleNeighborhoodBasis X) :
    ContractibleNeighborhoodBasis Y := by
  intro y U hy
  let P := (Opens.map e.hom).obj U
  have hy' : e.inv y ∈ P := by
    change e.hom (e.inv y) ∈ U
    rw [show e.hom (e.inv y) = y from ConcreteCategory.congr_hom e.inv_hom_id y]
    exact hy
  obtain ⟨V,hV,hC,hVU⟩ := hX (e.inv y) P hy'
  let W := (Opens.map e.inv).obj V
  have hW : W ≤ U := by
    intro x hx
    have hx' : e.hom (e.inv x) ∈ U := hVU hx
    rwa [show e.hom (e.inv x) = x from ConcreteCategory.congr_hom e.inv_hom_id x] at hx'
  let f := TopCat.homeoOfIso (inverseImageOpenIso e.symm V)
  exact ⟨W,hV, f.contractibleSpace_iff.mpr hC,hW⟩

private abbrev B := (Opens.map e.hom).obj O
private abbrev P := TopCat.Sheaf.pushforward Ab e.hom
private abbrev T := relativeAdditiveCochainPresheaf Y O ℚ
local instance homeomorphicPushforwardAdditive : (P e).Additive := ⟨by intros; rfl⟩
private abbrev s₁ := S Y O
private abbrev s₂ := S X (B e O)
private abbrev s₃ := (P e).mapCochainComplexPlus.obj (s₂ e O)
local instance homeomorphicPushforwardBounded : (s₃ e O).obj.IsStrictlyGE 0 := by
  change CochainComplex.IsStrictlyGE (((P e).mapHomologicalComplex z).obj (s₂ e O).obj) 0
  let : (s₂ e O).obj.IsStrictlyGE 0 := supportBounded X (B e O)
  infer_instance
private theorem s₃Flasque (n : ℤ) : ((s₃ e O).obj.X n).IsFlasque :=
  ⟨fun i => (sFlasque X (B e O) n).epi ((Opens.map e.hom).op.map i)⟩

private def evalPushforward (K : CochainComplex (A X) ℤ) :
    (Opens.map e.hom).op ⋙ sectionComplexPresheaf K ≅
      sectionComplexPresheaf (((P e).mapHomologicalComplex z).obj K) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; exact (Category.comp_id _).trans (Category.id_comp _).symm)

private def targetComparison (hX : ContractibleNeighborhoodBasis X) :
    T O ⟶ sectionComplexPresheaf (s₃ e O).obj :=
  (relativeAdditiveCochainsHomeomorph e O ℚ).hom ≫
    Functor.whiskerLeft (Opens.map e.hom).op (relativeCochainsToRationalInjectivePresheaf X hX (B e O)) ≫
    (evalPushforward e (s₂ e O).obj).hom

variable [MetrizableSpace X] [MetrizableSpace Y]
  [∀ U : Opens X, ParacompactSpace U] [∀ U : Opens Y, ParacompactSpace U]

private theorem targetQuasiIso (hX : ContractibleNeighborhoodBasis X) (U : (Opens Y)ᵒᵖ) :
    QuasiIso ((targetComparison e O hX).app U) := by
  let r := (relativeCochainsToRationalInjectivePresheaf X hX (B e O)).app (op ((Opens.map e.hom).obj U.unop))
  let : QuasiIso r := relativeCochainsToRationalInjectivePresheaf_quasiIso X hX (B e O) _
  change QuasiIso (((relativeAdditiveCochainsHomeomorph e O ℚ).app U).hom ≫ r ≫ _)
  infer_instance

private theorem cochainsBounded (U : (Opens Y)ᵒᵖ) : CochainComplex.IsStrictlyGE ((T O).obj U) 0 := by
  change CochainComplex.IsStrictlyGE ((_ : CochainComplex Ab ℕ).extend ComplexShape.embeddingUpNat) 0
  infer_instance

private def supportedModelIso (hX : ContractibleNeighborhoodBasis X) (hY : ContractibleNeighborhoodBasis Y) :=
  commonCochainSupportIso 0 (cochainsBounded O) (relativeCochainsToRationalInjectivePresheaf Y hY O)
    (targetComparison e O hX) (fun U => relativeCochainsToRationalInjectivePresheaf_quasiIso Y hY O U.unop)
    (targetQuasiIso e O hX)

/-- Transport of the actual supported model along the homeomorphism. -/
def rationalHomeomorphicSupportIso (hX : ContractibleNeighborhoodBasis X) (hY : ContractibleNeighborhoodBasis Y) :
    (Q Y).obj (s₁ O) ≅ (P e).rightDerivedFunctorPlus.obj ((Q X).obj (s₂ e O)) := by
  let F := P e
  let : F.IsEquivalence := (additivePushforwardEquivalence e).isEquivalence_functor
  let : Limits.PreservesFiniteLimits F := inferInstance
  let : Limits.PreservesFiniteColimits F := inferInstance
  let u := F.rightDerivedFunctorPlusUnit.app (s₂ e O)
  have hu : IsIso u := Mumford.DeligneIntersectionComplex.isIso_rightDerivedUnit_of_exact F _
  exact supportedModelIso e O hX hY ≪≫ (@asIso _ _ _ _ u hu)

#print axioms rationalHomeomorphicSupportIso

private abbrev raw (Z : TopCat.{0}) (U W : Opens Z) :=
  relativeSingularCochains Qₘ (TopCat.of W) (relativeOpenSubspace (U : Set Z) W)

private theorem relativePullback_top (n : ℕ) :
    (relativeCohomologyPresheafTopIso Qₘ Y (O : Set Y) n).inv ≫
      homologyMap ((relativeCochainPresheafPullback e.hom O ℚ).app (op ⊤)) n =
      relativeSingularCohomologyMap Qₘ e.hom (A := e.hom ⁻¹' (O : Set Y)) (B := (O : Set Y))
        (fun _ hx => hx) n ≫
      (relativeCohomologyPresheafTopIso Qₘ X (e.hom ⁻¹' (O : Set Y)) n).inv := by
  let i := (⊤ : Opens X).inclusion'
  let j := (⊤ : Opens Y).inclusion'
  let f := inverseImageOpenMap e.hom (⊤ : Opens Y)
  change homologyMap (relativeSingularCochainsMap Qₘ j (fun _ hx => hx)) n ≫
      homologyMap (relativeSingularCochainsMap Qₘ f (fun _ hx => hx)) n =
    homologyMap (relativeSingularCochainsMap Qₘ e.hom (fun _ hx => hx)) n ≫
      homologyMap (relativeSingularCochainsMap Qₘ i (fun _ hx => hx)) n
  rw [← homologyMap_comp,← homologyMap_comp,pairCochainPullback_comp,pairCochainPullback_comp]
  rfl

/-- The derived transport gives the pullback of actual relative
cochains across the specified homeomorphism. -/
theorem rationalHomeomorphicSupportIso_Betti (hX : ContractibleNeighborhoodBasis X)
    (hY : ContractibleNeighborhoodBasis Y) (n : ℕ) :
    let w := (additiveDerivedGlobalPushforwardIso e).app ((Q X).obj (s₂ e O))
    (relativeBettiDerivedSupportIso Y O n hY).hom ≫
        (G Y (n : ℤ)).map (rationalHomeomorphicSupportIso e O hX hY).hom ≫ (H (n : ℤ)).map w.hom =
    UQ.map (relativeSingularCohomologyMap Qₘ e.hom (A := e.hom ⁻¹' (O : Set Y)) (B := (O : Set Y))
      (fun _ hx => hx) n) ≫ (relativeBettiDerivedSupportIso X (B e O) n hX).hom := by
  intro w
  let F := G Y (n : ℤ)
  let J := H (n : ℤ)
  let a := relativeCochainsToRationalInjectivePresheaf Y hY O
  let b := relativeCochainsToRationalInjectivePresheaf X hX (B e O)
  let v := (relativeBettiDerivedSupportIso Y O n hY).hom
  let u := (relativeBettiDerivedSupportIso X (B e O) n hX).hom
  let e₁ := sectionComparison Y (s₁ O) (n : ℤ) 0 (sFlasque Y O)
  let e₂ := sectionComparison Y (s₃ e O) (n : ℤ) 0 (s₃Flasque e O)
  let e₃ := sectionComparison X (s₂ e O) (n : ℤ) 0 (sFlasque X (B e O))
  let j := (P e).rightDerivedFunctorPlusUnit.app (s₂ e O)
  let m := supportedModelIso e O hX hY
  let α := rationalCochainReindex (raw Y O ⊤) n
  let β := rationalCochainReindex (raw X (B e O) ⊤) n
  let r := (relativeCochainPresheafPullback e.hom O ℚ).app (op ⊤)
  let r' := ((relativeAdditiveCochainsHomeomorph e O ℚ).app (op ⊤)).hom
  let p := (relativeCohomologyPresheafTopIso Qₘ Y (O : Set Y) n).inv
  let q := (relativeCohomologyPresheafTopIso Qₘ X (e.hom ⁻¹' (O : Set Y)) n).inv
  let k := relativeSingularCohomologyMap Qₘ e.hom (A := e.hom ⁻¹' (O : Set Y)) (B := (O : Set Y))
    (fun _ hx => hx) n
  let g₁ := homologyMap (a.app (op ⊤)) (n : ℤ)
  let g₂ := homologyMap (b.app (op ⊤)) (n : ℤ)
  let g₃ := homologyMap ((targetComparison e O hX).app (op ⊤)) (n : ℤ)
  have hv : v ≫ e₁.hom = UQ.map p ≫ α ≫ g₁ := by
    exact (relativeBettiDerivedSupportIso_hom_section Y O n hY).trans (congrArg (UQ.map p ≫ ·)
      (relativeCochainsToRationalInjectivePresheaf_Betti Y hY O ⊤ n).symm)
  have hu : u ≫ e₃.hom = UQ.map q ≫ β ≫ g₂ := by
    exact (relativeBettiDerivedSupportIso_hom_section X (B e O) n hX).trans (congrArg (UQ.map q ≫ ·)
      (relativeCochainsToRationalInjectivePresheaf_Betti X hX (B e O) ⊤ n).symm)
  have hv' : v = UQ.map p ≫ α ≫ g₁ ≫ e₁.inv := by
    apply (cancel_mono e₁.hom).mp
    simp only [Category.assoc,e₁.inv_hom_id,Category.comp_id]
    exact hv
  have hW : F.map j ≫ J.map w.hom ≫ e₃.hom = e₂.hom := by
    change J.map ((Γ Y).rightDerivedFunctorPlus.map j) ≫ J.map w.hom ≫ e₃.hom = e₂.hom
    rw [← J.map_comp_assoc]
    exact additiveDerivedGlobalPushforwardIso_readout e (s₂ e O) (n : ℤ) 0 (sFlasque X (B e O))
  have hM : g₁ ≫ e₁.inv ≫ F.map m.hom ≫ e₂.hom = g₃ :=
    commonCochainSupportIso_readout 0 (cochainsBounded O) a (targetComparison e O hX)
      (fun U => relativeCochainsToRationalInjectivePresheaf_quasiIso Y hY O U.unop)
      (targetQuasiIso e O hX) (n : ℤ) 0 0 (sFlasque Y O) (s₃Flasque e O)
  have hR : α ≫ homologyMap r' (n : ℤ) = UQ.map (homologyMap r n) ≫ β :=
    rationalCochainReindex_naturality r n
  have hp : p ≫ homologyMap r n = k ≫ q := relativePullback_top e O n
  have hg : g₃ = homologyMap r' (n : ℤ) ≫ g₂ := by
    have hg' : (targetComparison e O hX).app (op ⊤) = r' ≫ b.app (op ⊤) ≫ 𝟙 _ := rfl
    change homologyMap ((targetComparison e O hX).app (op ⊤)) (n : ℤ) = _
    rw [hg',Category.comp_id,homologyMap_comp]
  apply (cancel_mono e₃.hom).mp
  change (v ≫ F.map (m.hom ≫ j) ≫ J.map w.hom) ≫ e₃.hom = (UQ.map k ≫ u) ≫ e₃.hom
  rw [F.map_comp,hv',Category.assoc,Category.assoc]
  simp only [Category.assoc,hW,hu]
  calc
    UQ.map p ≫ α ≫ g₁ ≫ e₁.inv ≫ F.map m.hom ≫ e₂.hom =
        UQ.map p ≫ α ≫ g₃ := by
      exact congrArg (fun z => UQ.map p ≫ α ≫ z) hM
    _ = UQ.map p ≫ α ≫ homologyMap r' (n : ℤ) ≫ g₂ :=
      congrArg (fun z => UQ.map p ≫ α ≫ z) hg
    _ = UQ.map p ≫ UQ.map (homologyMap r n) ≫ β ≫ g₂ :=
      (congrArg (fun z => UQ.map p ≫ z ≫ g₂) hR).trans
        (congrArg (UQ.map p ≫ ·) (Category.assoc _ _ _))
    _ = UQ.map (k ≫ q) ≫ β ≫ g₂ := by
      rw [← UQ.map_comp_assoc,hp]

#print axioms rationalHomeomorphicSupportIso_Betti

end
end MumfordUpstream.RelativeSheafRationalComplex
