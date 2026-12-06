import MumfordUpstream.CommonCochainSupportReadout
import MumfordUpstream.RelativeNestedSupportPresheaf
import MumfordUpstream.RationalSingularSupportDerivedReadout
import MumfordUpstream.SupportedDerivedRestriction
import MumfordUpstream.OpenPushforwardGlobalReadout
import MumfordUpstream.OpenRestrictionCounit

/-! The augmented support models on an open and in the larger ambient
space both read the actual relative cochains of the same open pair. -/

namespace MumfordUpstream.RelativeSheafRationalComplex

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.DerivedCochainSheafificationReadout MumfordUpstream.SupportedDerivedRestriction
open MumfordUpstream.SupportedInjectiveCohomologyDeck
open MumfordUpstream.OpenPushforwardGlobalReadout
open MumfordUpstream.RelativeBettiInjectiveRestriction
open MumfordUpstream.RelativeBettiDerivedOpenRestriction
open MumfordUpstream.FlasqueSectionTruncation
open MumfordUpstream.InvariantOpenDerivedSupportBetti MumfordUpstream.SupportedRestriction
open MumfordUpstream.DerivedRestrictionAdjunction MumfordUpstream.OpenRestrictionCounit
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev z := ComplexShape.up ℤ
private abbrev e := ComplexShape.embeddingUpNat
private abbrev I (X : TopCat.{0}) := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
private abbrev I₀ (X : TopCat.{0}) : CochainComplex.Plus (A X) :=
  ⟨I X,⟨0,SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE X⟩⟩

local instance rationalOpenSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance rationalOpenAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _

variable (X : TopCat.{0}) (V O : Opens X) (h : O ≤ V)

variable {X} in
private abbrev Y := TopCat.of V
local instance rationalOpenInsideSheafDerived : HasDerivedCategory (A (Y V)) :=
  HasDerivedCategory.standard _
variable {X} in
private abbrev J := TopCat.Sheaf.pushforward Ab V.inclusion'
variable {X} in
private abbrev O' := (Opens.map V.inclusion').obj O
private abbrev N := sheafSectionsBetweenOpens X h
local instance : (J V).Additive := ⟨by intros; rfl⟩
local instance : (N X V O h).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (Limits.kernel.ι _)).mp
    simp [N,sheafSectionsBetweenOpens,Preadditive.add_comp,Preadditive.comp_add]
local instance rationalOpenSupportFunctorAdditive (B : TopCat.{0}) (U : Opens B) :
    (sheafSectionsSupportedOutside B U).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (Limits.kernel.ι _)).mp
    simp [sheafSectionsSupportedOutside,Preadditive.add_comp,Preadditive.comp_add]

private abbrev T₁ : CochainComplex.Plus (A X) := (N X V O h).mapCochainComplexPlus.obj (I₀ X)
variable {X} in
private theorem supportOnOpen_strictlyGE :
    CochainComplex.IsStrictlyGE (supportedInjectiveComplex (Y V) (O' V O)) 0 := by
  let : (I (Y V)).IsStrictlyGE 0 := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE (Y V)
  let : (sheafSectionsSupportedOutside (Y V) (O' V O)).Additive := rationalOpenSupportFunctorAdditive (Y V) (O' V O)
  change CochainComplex.IsStrictlyGE
    (((sheafSectionsSupportedOutside (Y V) (O' V O)).mapHomologicalComplex z).obj (I (Y V))) 0
  infer_instance
variable {X} in
private abbrev S₂ : CochainComplex.Plus (A (Y V)) :=
  ⟨supportedInjectiveComplex (Y V) (O' V O),⟨0,supportOnOpen_strictlyGE V O⟩⟩
variable {X} in
private abbrev T₂ : CochainComplex.Plus (A X) := (J V).mapCochainComplexPlus.obj (S₂ V O)
local instance rationalOpenFirstBounded : (T₁ X V O h).obj.IsStrictlyGE 0 := by
  let : (I X).IsStrictlyGE 0 := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE X
  change CochainComplex.IsStrictlyGE (((N X V O h).mapHomologicalComplex z).obj (I X)) 0
  infer_instance
local instance rationalOpenInsideBounded : (S₂ V O).obj.IsStrictlyGE 0 := supportOnOpen_strictlyGE V O
local instance rationalOpenPushedBounded : (T₂ V O).obj.IsStrictlyGE 0 := by
  let : (S₂ V O).obj.IsStrictlyGE 0 := supportOnOpen_strictlyGE V O
  change CochainComplex.IsStrictlyGE (((J V).mapHomologicalComplex z).obj (S₂ V O).obj) 0
  infer_instance
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)

private abbrev P := (intersectionOpenFunctor V).op ⋙ relativeAdditiveCochainPresheaf X O ℚ
private theorem P_bounded (W : (Opens X)ᵒᵖ) : CochainComplex.IsStrictlyGE ((P X V O).obj W) 0 := by
  change CochainComplex.IsStrictlyGE ((_ : CochainComplex Ab ℕ).extend e) 0
  infer_instance

private def firstMap (hX : ContractibleNeighborhoodBasis X) : P X V O ⟶ sectionComplexPresheaf (T₁ X V O h).obj :=
  Functor.whiskerLeft (intersectionOpenFunctor V).op (relativeCochainsToRationalInjectivePresheaf X hX O) ≫
    (nestedSupportSectionPresheafIso X V O h (I X)).inv

variable {X} in
private def pushforwardSectionIso (K : CochainComplex (A (Y V)) ℤ) :
    (Opens.map V.inclusion').op ⋙ sectionComplexPresheaf K ≅
      sectionComplexPresheaf (((J V).mapHomologicalComplex z).obj K) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro U W i
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

private def secondMap (hY : ContractibleNeighborhoodBasis (Y V)) : P X V O ⟶ sectionComplexPresheaf (T₂ V O).obj :=
  (relativeAdditiveCochainsOnOpen V O ℚ).hom ≫
    Functor.whiskerLeft (Opens.map V.inclusion').op
      (relativeCochainsToRationalInjectivePresheaf (Y V) hY (O' V O)) ≫
    (pushforwardSectionIso V (S₂ V O).obj).hom

variable [MetrizableSpace X] [MetrizableSpace (Y V)] [∀ U : Opens X, ParacompactSpace U]
  [∀ U : Opens (Y V), ParacompactSpace U]

private theorem firstMap_quasiIso (hX : ContractibleNeighborhoodBasis X) (W : (Opens X)ᵒᵖ) :
    QuasiIso ((firstMap X V O h hX).app W) := by
  let a := (relativeCochainsToRationalInjectivePresheaf X hX O).app (op (W.unop ⊓ V))
  let : QuasiIso a := relativeCochainsToRationalInjectivePresheaf_quasiIso X hX O _
  change QuasiIso (a ≫ ((nestedSupportSectionPresheafIso X V O h (I X)).app W).inv)
  infer_instance

private theorem secondMap_quasiIso (hY : ContractibleNeighborhoodBasis (Y V)) (W : (Opens X)ᵒᵖ) :
    QuasiIso ((secondMap X V O hY).app W) := by
  let a := (relativeCochainsToRationalInjectivePresheaf (Y V) hY (O' V O)).app (op ((Opens.map V.inclusion').obj W.unop))
  let : QuasiIso a := relativeCochainsToRationalInjectivePresheaf_quasiIso (Y V) hY (O' V O) _
  change QuasiIso (((relativeAdditiveCochainsOnOpen V O ℚ).app W).hom ≫ a ≫ _)
  infer_instance

/-- The derived support on the actual open compares to the nested
ambient support through the same presheaf of relative cochains. -/
def rationalOpenSupportComparison (hX : ContractibleNeighborhoodBasis X) (hY : ContractibleNeighborhoodBasis (Y V)) :
    (Q X).obj (T₁ X V O h) ≅ (Q X).obj (T₂ V O) :=
  commonCochainSupportIso 0 (P_bounded X V O) (firstMap X V O h hX) (secondMap X V O hY)
    (firstMap_quasiIso X V O h hX) (secondMap_quasiIso X V O hY)

#print axioms rationalOpenSupportComparison

private abbrev Γ (B : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor B
local instance rationalOpenΓAdd (B : TopCat.{0}) : (Γ B).Additive := ⟨by intros; rfl⟩
local instance rationalOpenYΓAdd : (Γ (Y V)).Additive := ⟨by intros; rfl⟩
private abbrev D (B : TopCat.{0}) (n : ℤ) := (Γ B).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n
private abbrev IQ := ModuleCat.of ℚ ℚ
private abbrev UQ : ModuleCat.{0} ℚ ⥤ Ab := forget₂ _ _

private theorem injectiveFlasque (B : TopCat.{0}) (n : ℤ) : ((I B).X n).IsFlasque :=
  InjectiveFlasque.TopCat.injective_isFlasque B _

private theorem supportedFlasque (B : TopCat.{0}) (U : Opens B) (n : ℤ) :
    (((sheafSectionsSupportedOutside B U).obj ((I B).X n))).IsFlasque := by
  let := injectiveFlasque B n
  exact FlasqueSections.TopCat.Sheaf.sheafSectionsSupportedOutside_isFlasque B U _

private theorem t₁Flasque (n : ℤ) : ((T₁ X V O h).obj.X n).IsFlasque := by
  let L := (sheafSectionsSupportedOutside X O).obj ((I X).X n)
  let hd := supportRestrictionToNestedIso X h ((I X).X n)
  let hf : ((openRestrictionPushforward X V).obj L).IsFlasque :=
    ⟨fun i => (supportedFlasque X O n).epi _⟩
  exact FlasqueQuasiIso.TopCat.IsFlasque.of_iso hd.symm

variable {X} in
private theorem s₂Flasque (n : ℤ) : ((S₂ V O).obj.X n).IsFlasque :=
  supportedFlasque (Y V) (O' V O) n

variable {X} in
private theorem t₂Flasque (n : ℤ) : ((T₂ V O).obj.X n).IsFlasque :=
  ⟨fun i => (s₂Flasque V O n).epi ((Opens.map V.inclusion').op.map i)⟩

variable {X} in
private abbrev j₀ := V.isOpenEmbedding.sheafPullback Ab
local instance : (j₀ V).Additive := OpenRestriction.TopCat.openSheafRestriction_additive X V
private abbrev L := ((sheafSectionsSupportedOutside X O ⋙ j₀ V).mapCochainComplexPlus).obj (I₀ X)
private abbrev l := supportedRestrictionDerivedIso X h (I₀ X) 0 (injectiveFlasque X)

/-- Comparison of the independent resolution on the open with the
derived open restriction of the original ambient support. -/
def rationalOpenSupportModelComparison (hX : ContractibleNeighborhoodBasis X)
    (hY : ContractibleNeighborhoodBasis (Y V)) :
    (J V).rightDerivedFunctorPlus.obj ((Q (Y V)).obj (L X V O)) ≅
      (J V).rightDerivedFunctorPlus.obj ((Q (Y V)).obj (S₂ V O)) := by
  let u := (J V).rightDerivedFunctorPlusUnit.app (S₂ V O)
  let : (S₂ V O).obj.IsStrictlyGE 0 := supportOnOpen_strictlyGE V O
  have hu : IsIso u := openPushforwardUnit_isIso_of_flasque V (S₂ V O) 0 (s₂Flasque V O)
  exact (l X V O h).symm ≪≫ rationalOpenSupportComparison X V O h hX hY ≪≫ (@asIso _ _ _ _ u hu)

local instance rationalOpenRestrictionLimits : Limits.PreservesFiniteLimits (j₀ V) :=
  OpenRestriction.TopCat.openSheafRestriction_preservesFiniteLimits X V
local instance rationalOpenRestrictionColimits : Limits.PreservesFiniteColimits (j₀ V) :=
  OpenRestriction.TopCat.openSheafRestriction_preservesFiniteColimits X V

private abbrev adj := exactLeftDerivedAdjunction (j₀ V) (J V)
  (OpenRestriction.TopCat.openSheafRestrictionAdjunction X V)

private def counitIso (K : DerivedCategory.Plus (A (Y V))) :=
  @asIso _ _ _ _ ((adj X V).counit.app K)
    (exactLeftDerivedAdjunction_counit_isIso _ _ _
      (openSheafRestrictionCounit_isIso X V) K)

/-- The normalized comparison descends to the actual larger open. -/
def rationalOpenSupportIso (hX : ContractibleNeighborhoodBasis X) (hY : ContractibleNeighborhoodBasis (Y V)) :
    (Q (Y V)).obj (L X V O) ≅ (Q (Y V)).obj (S₂ V O) :=
  (counitIso X V _).symm ≪≫
    (j₀ V).rightDerivedFunctorPlus.mapIso (rationalOpenSupportModelComparison X V O h hX hY) ≪≫
    counitIso X V _

theorem rationalOpenSupportIso_pushforward (hX : ContractibleNeighborhoodBasis X)
    (hY : ContractibleNeighborhoodBasis (Y V)) :
    (J V).rightDerivedFunctorPlus.mapIso (rationalOpenSupportIso X V O h hX hY) =
      rationalOpenSupportModelComparison X V O h hX hY := by
  let f := (J V).rightDerivedFunctorPlus
  let g := (j₀ V).rightDerivedFunctorPlus
  let a := adj X V
  let e := rationalOpenSupportModelComparison X V O h hX hY
  let S := (Q (Y V)).obj (L X V O)
  let T := (Q (Y V)).obj (S₂ V O)
  let p := counitIso X V S
  let q := counitIso X V T
  have hp : f.map p.inv = a.unit.app (f.obj S) := by
    apply (cancel_mono (f.map p.hom)).mp
    rw [← f.map_comp,p.inv_hom_id,f.map_id]
    exact (a.right_triangle_components S).symm
  apply Iso.ext
  change f.map (p.inv ≫ g.map e.hom ≫ q.hom) = e.hom
  have hn : a.unit.app (f.obj S) ≫ f.map (g.map e.hom) = e.hom ≫ a.unit.app (f.obj T) :=
    (a.unit.naturality e.hom).symm
  rw [f.map_comp,f.map_comp,hp,← Category.assoc,hn,Category.assoc]
  exact (congrArg (e.hom ≫ ·) (a.right_triangle_components T)).trans (Category.comp_id _)

private abbrev raw (B : TopCat.{0}) (U W : Opens B) :=
  relativeSingularCochains IQ (TopCat.of W) (relativeOpenSubspace (U : Set B) W)

/-- Forget the rational scalar structure of an actual cochain group and
read its class in the same complex indexed by integers. -/
def rationalCochainReindex (K : CochainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ) :=
  ((K.sc n).mapHomologyIso UQ).inv ≫
    ((((UQ.mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso e (j := n) rfl).inv)

theorem rationalCochainReindex_naturality {K L : CochainComplex (ModuleCat.{0} ℚ) ℕ} (r : K ⟶ L) (n : ℕ) :
    rationalCochainReindex K n ≫ homologyMap (extendMap ((UQ.mapHomologicalComplex (.up ℕ)).map r) e) (n : ℤ) =
      UQ.map (homologyMap r n) ≫ rationalCochainReindex L n := by
  let W := UQ.mapHomologicalComplex (.up ℕ)
  let s := W.map r
  let α := ((W.obj K).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl)
  let β := ((W.obj L).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl)
  let p := (K.sc n).mapHomologyIso UQ
  let q := (L.sc n).mapHomologyIso UQ
  let r' := extendMap s e
  have h₀ : homologyMap r' (n : ℤ) ≫ β.hom = α.hom ≫ homologyMap s n :=
    HomologicalComplex.extendHomologyIso_hom_naturality s e (j := n) (j' := (n : ℤ)) rfl
  have h₁ : p.inv ≫ homologyMap s n = UQ.map (homologyMap r n) ≫ q.inv :=
    (ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor (ModuleCat.{0} ℚ) (.up ℕ) n).map r) UQ).symm
  change (p.inv ≫ α.inv) ≫ homologyMap r' (n : ℤ) = UQ.map (homologyMap r n) ≫ (q.inv ≫ β.inv)
  apply (cancel_mono β.hom).mp
  simp only [Category.assoc,h₀,α.inv_hom_id_assoc,β.inv_hom_id]
  exact h₁.trans (congrArg (UQ.map (homologyMap r n) ≫ ·) (Category.comp_id q.inv).symm)

private abbrev idx (B : TopCat.{0}) (U W : Opens B) (n : ℕ) := rationalCochainReindex (raw B U W) n

/-- The comparison on global sections preserves the actual rational
cochains after changing from ambient opens to opens in the subspace. -/
theorem rationalOpenSupportModelComparison_readout (hX : ContractibleNeighborhoodBasis X)
    (hY : ContractibleNeighborhoodBasis (Y V)) (n : ℕ) :
    let u := relativeBettiToRestrictedDerivedSupportIso X h hX n
    let w := (openPushforwardDerivedGlobalIso V).app ((Q (Y V)).obj (S₂ V O))
    let c := (D X (n : ℤ)).map (rationalOpenSupportModelComparison X V O h hX hY).hom ≫
      (DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)).map w.hom
    let k := relativeBettiDerivedSupportIso (Y V) (O' V O) n hY
    u.hom ≫ c =
      UQ.map (homologyMap (relativeCochainIso V O ℚ ⊤).hom n ≫
        (relativeCohomologyPresheafTopIso IQ (Y V) (V.inclusion' ⁻¹' (O : Set X)) n).hom) ≫ k.hom := by
  intro u w c k
  let F := D X (n : ℤ)
  let a := relativeCochainsToRationalInjectivePresheaf X hX O
  let b := relativeCochainsToRationalInjectivePresheaf (Y V) hY (O' V O)
  let e₁ := sectionComparison X (T₁ X V O h) (n : ℤ) 0 (t₁Flasque X V O h)
  let e₂ := sectionComparison X (T₂ V O) (n : ℤ) 0 (t₂Flasque V O)
  let e₃ := sectionComparison (Y V) (S₂ V O) (n : ℤ) 0 (s₂Flasque V O)
  let m := rationalOpenSupportComparison X V O h hX hY
  let σ := ((nestedSupportSectionPresheafIso X V O h (I X)).app (op ⊤))
  let j := (J V).rightDerivedFunctorPlusUnit.app (S₂ V O)
  let B := idx X O (⊤ ⊓ V) n
  let B' := idx (Y V) (O' V O) ⊤ n
  let r := (relativeCochainIso V O ℚ ⊤).hom
  let r' := ((relativeAdditiveCochainsOnOpen V O ℚ).app (op ⊤)).hom
  have hu : u.hom = B ≫ homologyMap ((firstMap X V O h hX).app (op ⊤)) (n : ℤ) ≫ e₁.inv ≫
      F.map (l X V O h).hom := by
    let a₀ := a.app (op (⊤ ⊓ V))
    have h₁ : B ≫ homologyMap a₀ (n : ℤ) = (relativeBettiToInjectiveSectionsIsoOn hX O (⊤ ⊓ V) n).hom :=
      relativeCochainsToRationalInjectivePresheaf_Betti X hX O (⊤ ⊓ V) n
    change (relativeBettiToInjectiveSectionsIsoOn hX O (⊤ ⊓ V) n).hom ≫
      homologyMap σ.inv (n : ℤ) ≫ e₁.inv ≫ F.map (l X V O h).hom = _
    have ha : (firstMap X V O h hX).app (op ⊤) = a₀ ≫ σ.inv := rfl
    rw [ha,homologyMap_comp,← h₁]
    simp only [Category.assoc]
  have hm := commonCochainSupportIso_readout 0 (P_bounded X V O) (firstMap X V O h hX) (secondMap X V O hY)
    (firstMap_quasiIso X V O h hX) (secondMap_quasiIso X V O hY) (n : ℤ) 0 0
    (t₁Flasque X V O h) (t₂Flasque V O)
  have hk := relativeBettiDerivedSupportIso_hom_section (Y V) (O' V O) n hY
  have hv := openPushforwardDerivedGlobalIso_readout V (S₂ V O) (n : ℤ) 0 (s₂Flasque V O)
  have hB : B ≫ homologyMap r' (n : ℤ) = UQ.map (homologyMap r n) ≫ B' :=
    rationalCochainReindex_naturality r n
  apply (cancel_mono e₃.hom).mp
  have hc : F.map (l X V O h).hom ≫ c = F.map m.hom ≫ F.map j ≫
      (DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)).map w.hom := by
    change F.map (l X V O h).hom ≫ (F.map ((l X V O h).inv ≫ m.hom ≫ j) ≫ _) = _
    simp only [F.map_comp,Category.assoc,Iso.hom_inv_id_map_assoc]
  let hₙ := (DerivedCategory.Plus.homologyFunctor Ab (n : ℤ))
  let f₁ := homologyMap ((firstMap X V O h hX).app (op ⊤)) (n : ℤ)
  let f₂ := homologyMap ((secondMap X V O hY).app (op ⊤)) (n : ℤ)
  let b₀ := (relativeBettiToInjectiveSectionsIsoOn hY (O' V O) ⊤ n).hom
  have hV : F.map j ≫ hₙ.map w.hom ≫ e₃.hom = e₂.hom := by
    change hₙ.map ((Γ X).rightDerivedFunctorPlus.map j) ≫ hₙ.map w.hom ≫ e₃.hom = e₂.hom
    rw [← hₙ.map_comp_assoc]
    exact hv
  have hM : f₁ ≫ e₁.inv ≫ F.map m.hom ≫ e₂.hom = f₂ := hm
  have ha₂ : (secondMap X V O hY).app (op ⊤) = r' ≫ b.app (op ⊤) ≫ 𝟙 _ := rfl
  have h₂ : B' ≫ homologyMap (b.app (op ⊤)) (n : ℤ) = b₀ :=
    relativeCochainsToRationalInjectivePresheaf_Betti (Y V) hY (O' V O) ⊤ n
  let q₀ := relativeCohomologyPresheafTopIso IQ (Y V) (V.inclusion' ⁻¹' (O : Set X)) n
  have hK : k.hom ≫ e₃.hom = UQ.map q₀.inv ≫ b₀ := hk
  change (u.hom ≫ c) ≫ e₃.hom = (UQ.map (homologyMap r n ≫ q₀.hom) ≫ k.hom) ≫ e₃.hom
  calc
    _ = B ≫ f₁ ≫ e₁.inv ≫ (F.map (l X V O h).hom ≫ c) ≫ e₃.hom := by
      rw [hu]
      simp only [Category.assoc]
      rfl
    _ = B ≫ f₁ ≫ e₁.inv ≫ F.map m.hom ≫ e₂.hom := by
      rw [hc]
      simp only [Category.assoc]
      exact congrArg (fun t => B ≫ f₁ ≫ e₁.inv ≫ F.map m.hom ≫ t) hV
    _ = B ≫ f₂ := congrArg (B ≫ ·) hM
    _ = UQ.map (homologyMap r n) ≫ b₀ := by
      change B ≫ homologyMap ((secondMap X V O hY).app (op ⊤)) (n : ℤ) = _
      rw [ha₂,Category.comp_id,homologyMap_comp,← Category.assoc,hB,Category.assoc,h₂]
    _ = _ := by
      rw [Category.assoc,hK,UQ.map_comp]
      simp only [Category.assoc,Iso.hom_inv_id_map_assoc]

#print axioms rationalOpenSupportModelComparison_readout

/-- After descent to the open, the comparison on actual cochains
agrees with the normalized derived support isomorphism. -/
theorem rationalOpenSupportIso_Betti (hX : ContractibleNeighborhoodBasis X)
    (hY : ContractibleNeighborhoodBasis (Y V)) (n : ℕ) :
    let P₀ := (J V).rightDerivedFunctorPlus
    let L₀ := (Q (Y V)).obj (L X V O)
    let H₀ := DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)
    (relativeBettiToRestrictedDerivedSupportIso X h hX n).hom ≫
      H₀.map ((openPushforwardDerivedGlobalIso V).hom.app L₀) ≫
      (D (Y V) (n : ℤ)).map (rationalOpenSupportIso X V O h hX hY).hom =
    UQ.map (homologyMap (relativeCochainIso V O ℚ ⊤).hom n ≫
        (relativeCohomologyPresheafTopIso IQ (Y V) (V.inclusion' ⁻¹' (O : Set X)) n).hom) ≫
      (relativeBettiDerivedSupportIso (Y V) (O' V O) n hY).hom := by
  intro P₀ L₀ H₀
  let e := openPushforwardDerivedGlobalIso V
  let u := rationalOpenSupportIso X V O h hX hY
  let F := D X (n : ℤ)
  have hn := e.hom.naturality u.hom
  change ((Γ X).rightDerivedFunctorPlus).map (P₀.map u.hom) ≫ e.hom.app _ =
    e.hom.app L₀ ≫ ((Γ (Y V)).rightDerivedFunctorPlus).map u.hom at hn
  have he := congrArg Iso.hom (rationalOpenSupportIso_pushforward X V O h hX hY)
  change P₀.map u.hom = (rationalOpenSupportModelComparison X V O h hX hY).hom at he
  have hh := congrArg H₀.map hn
  simp only [H₀.map_comp] at hh
  change (relativeBettiToRestrictedDerivedSupportIso X h hX n).hom ≫
    (H₀.map (e.hom.app L₀) ≫ H₀.map (((Γ (Y V)).rightDerivedFunctorPlus).map u.hom)) = _
  rw [← hh,he]
  exact (Category.assoc _ _ _).trans (rationalOpenSupportModelComparison_readout X V O h hX hY n)

#print axioms rationalOpenSupportIso_Betti

end
end MumfordUpstream.RelativeSheafRationalComplex
