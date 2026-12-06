import MumfordUpstream.ComplexLocalizationTriangle
import MumfordUpstream.OpenPushforwardGlobalReadout

/-! On the complement, the ordinary localization triangle uses the
augmented injective resolution of the constant sheaf of that open. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits
open TopologicalSpace HomologicalComplex
open MumfordUpstream.FlasqueSectionTruncation MumfordUpstream.OpenPushforwardGlobalReadout
open MumfordUpstream.RelativeBettiDerivedOpenRestriction
open MumfordUpstream.SupportedDerivedRestriction Mumford.DeligneIntersectionComplex
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance locOpenSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance locOpenAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance locOpenΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev Y {X : TopCat.{0}} (U : Opens X) := TopCat.of U
private abbrev P {X : TopCat.{0}} (U : Opens X) := TopCat.Sheaf.pushforward Ab U.inclusion'
private abbrev R (X : TopCat.{0}) (U : Opens X) := openRestrictionPushforward X U
local instance locOpenPAdd {X : TopCat.{0}} (U : Opens X) : (P U).Additive := ⟨by intros; rfl⟩
local instance locOpenRAdd (X : TopCat.{0}) (U : Opens X) : (R X U).Additive := ⟨by intros; rfl⟩

private abbrev I (X : TopCat.{0}) : CochainComplex.Plus (A X) :=
  ⟨complexConstantInjectiveComplex X,⟨0,complexConstantInjectiveComplex_isStrictlyGE X⟩⟩
private abbrev J (X : TopCat.{0}) : CochainComplex.Plus (A X) :=
  ⟨((CochainComplex.single₀ (A X)).obj
    ((constantSheaf (Opens.grothendieckTopology X) Ab).obj (AddCommGrpCat.of ℂ))).extend
      ComplexShape.embeddingUpNat,⟨0,inferInstance⟩⟩
private abbrev aug (X : TopCat.{0}) : J X ⟶ I X := ⟨constantAugmentation X⟩

abbrev restrictedAmbientOpenComplex (X : TopCat.{0}) (U : Opens X) :
    CochainComplex.Plus (A X) := (R X U).mapCochainComplexPlus.obj (I X)

/-- The independent complex on the open, pushed to the ambient space. -/
abbrev directImageOpenInjectiveComplex (X : TopCat.{0}) (U : Opens X) :
    CochainComplex.Plus (A X) := (P U).mapCochainComplexPlus.obj (I (Y U))

theorem directImageOpenInjectiveComplex_flasque (X : TopCat.{0}) (U : Opens X) (n : ℤ) :
    ((directImageOpenInjectiveComplex X U).obj.X n).IsFlasque := by
  let L := I (Y U)
  have h : (L.obj.X n).IsFlasque :=
    @InjectiveFlasque.TopCat.injective_isFlasque (Y U) (L.obj.X n)
      (complexConstantInjectiveComplex_injective (Y U) n)
  change ((P U).obj (L.obj.X n)).IsFlasque
  exact ⟨fun k => h.epi ((Opens.map U.inclusion').op.map k)⟩

private abbrev UJ {X : TopCat.{0}} (U : Opens X) := (P U).rightDerivedFunctorPlusUnit
private abbrev compare (X : TopCat.{0}) (U : Opens X) :
    restrictedAmbientOpenComplex X U ⟶ (P U).mapCochainComplexPlus.obj (I (Y U)) :=
  ⟨ambientRestrictionDirectImageComparison X U⟩

private theorem injectiveAugmentation_isIso (X : TopCat.{0}) : IsIso ((Q X).map (aug X)) := by
  let i := OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℂ)
  exact Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) (aug X)
    ((HomologicalComplex.quasiIso_extendMap_iff i.ι ComplexShape.embeddingUpNat).mpr i.quasiIso)

theorem restrictedAmbientOpenComplex_flasque (X : TopCat.{0}) (U : Opens X) (n : ℤ) :
    (restrictedAmbientOpenComplex X U).obj.X n |>.IsFlasque := by
  let L := (complexConstantInjectiveComplex X).X n
  let R₀ := U.isOpenEmbedding.sheafPullback Ab
  let : L.IsFlasque := InjectiveFlasque.TopCat.injective_isFlasque X L
  let h := OpenRestriction.TopCat.openSheafRestriction_isFlasque X U L
  change ((P U).obj (R₀.obj L)).IsFlasque
  exact ⟨fun j => h.epi ((Opens.map U.inclusion').op.map j)⟩

private theorem restrictedAmbientOpenComplex_bound (X : TopCat.{0}) (U : Opens X) :
    (restrictedAmbientOpenComplex X U).obj.IsStrictlyGE 0 := by
  change CochainComplex.IsStrictlyGE
    (((R X U).mapHomologicalComplex (.up ℤ)).obj (complexConstantInjectiveComplex X)) 0
  infer_instance

/-- Derived sections of the open target of the localization triangle. -/
def ordinaryLocalizationOpenGlobalIso (X : TopCat.{0}) (U : Opens X) :
    (G X).obj (ordinaryLocalizationTriangle X U).obj₂ ≅
      (G (Y U)).obj (additiveConstantInDerived (Y U)) :=
  (openPushforwardDerivedGlobalIso U).app (additiveConstantInDerived (Y U))

/-- The independently augmented resolution of the complement gives
the same global cochain class as restricting the ambient resolution. -/
theorem ordinaryLocalizationOpenGlobalIso_injective (X : TopCat.{0}) (U : Opens X) (n : ℤ) :
    let K := restrictedAmbientOpenComplex X U
    let hK := restrictedAmbientOpenComplex_bound X U
    let hI := complexConstantInjectiveComplex_isStrictlyGE (Y U)
    let L := (P U).mapCochainComplexPlus.obj (I (Y U))
    (H n).map (ordinaryLocalizationOpenGlobalIso X U).hom ≫
      (H n).map ((G (Y U)).map ((Q (Y U)).map (aug (Y U)))) ≫
      (@sectionComparison (Y U) (I (Y U)) n 0 hI
        (fun j => by
          letI : Injective ((I (Y U)).obj.X j) := complexConstantInjectiveComplex_injective (Y U) j
          exact InjectiveFlasque.TopCat.injective_isFlasque (Y U) ((I (Y U)).obj.X j))).hom =
    (G X ⋙ H n).map (additiveLocalizationArrowIso X U).inv.right ≫
      (@sectionComparison X K n 0 hK (restrictedAmbientOpenComplex_flasque X U)).hom ≫
      homologyMap (((Γ X).mapCochainComplexPlus.map (compare X U)).hom) n := by
  dsimp only
  let Y₀ := Y U
  let K := restrictedAmbientOpenComplex X U
  let L := (P U).mapCochainComplexPlus.obj (I Y₀)
  let F := G X
  let E := G Y₀
  let q := Q X
  let q' := Q Y₀
  let p := (P U).rightDerivedFunctorPlus
  let a := q'.map (aug Y₀)
  let b := q.map (compare X U)
  let u := (UJ U).app (I Y₀)
  let θ := (openPushforwardDerivedGlobalIso U).hom
  let c := (additiveLocalizationArrowIso X U).hom.right
  let c' := (additiveLocalizationArrowIso X U).inv.right
  let : IsIso a := injectiveAugmentation_isIso Y₀
  let : ∀ j, Injective ((I Y₀).obj.X j) := complexConstantInjectiveComplex_injective Y₀
  let : IsIso u := by dsimp only [u,UJ]; rw [(P U).rightDerivedFunctorPlusUnit_app]; infer_instance
  have hc : c = b ≫ u ≫ p.map (inv a) := by rfl
  have hA : F.map (p.map (inv a)) ≫ θ.app (q'.obj (J Y₀)) ≫ E.map a =
      θ.app (q'.obj (I Y₀)) := by
    have hn : F.map (p.map (inv a)) ≫ θ.app (q'.obj (J Y₀)) =
        θ.app (q'.obj (I Y₀)) ≫ E.map (inv a) := θ.naturality (inv a)
    rw [reassoc_of% hn,← E.map_comp,IsIso.inv_hom_id,E.map_id]
    exact Category.comp_id _
  have h₀ : F.map c ≫ (θ.app (q'.obj (J Y₀)) ≫ E.map a) =
      F.map b ≫ F.map u ≫ θ.app (q'.obj (I Y₀)) := by
    rw [hc,F.map_comp,F.map_comp]
    simp only [Category.assoc,hA]
  have hi : c' ≫ c = 𝟙 _ :=
    ((Arrow.rightFunc (C := DerivedCategory.Plus (A X))).mapIso (additiveLocalizationArrowIso X U)).inv_hom_id
  have h₁ : θ.app (q'.obj (J Y₀)) ≫ E.map a =
      F.map c' ≫ F.map b ≫ F.map u ≫ θ.app (q'.obj (I Y₀)) := by
    have h := congrArg (F.map c' ≫ ·) h₀
    rw [← Category.assoc,← F.map_comp,hi,F.map_id,Category.id_comp] at h
    exact h
  let : K.obj.IsStrictlyGE 0 := restrictedAmbientOpenComplex_bound X U
  let : (I Y₀).obj.IsStrictlyGE 0 := complexConstantInjectiveComplex_isStrictlyGE Y₀
  let : L.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((P U).mapHomologicalComplex (.up ℤ)).obj
      (complexConstantInjectiveComplex Y₀)) 0
    infer_instance
  let hI (j : ℤ) : ((I Y₀).obj.X j).IsFlasque := InjectiveFlasque.TopCat.injective_isFlasque Y₀ _
  let hL (j : ℤ) : (L.obj.X j).IsFlasque := ⟨fun k => (hI j).epi ((Opens.map U.inclusion').op.map k)⟩
  let k := H n
  have h₂ := openPushforwardDerivedGlobalIso_readout U (I Y₀) n 0 hI
  change k.map (F.map u ≫ θ.app (q'.obj (I Y₀))) ≫ (sectionComparison Y₀ (I Y₀) n 0 hI).hom =
    (sectionComparison X L n 0 hL).hom at h₂
  have h₃ := flasqueSectionComparison_naturality (compare X U) n 0
    (restrictedAmbientOpenComplex_flasque X U) hL
  change k.map (θ.app (q'.obj (J Y₀))) ≫ k.map (E.map a) ≫ (sectionComparison Y₀ (I Y₀) n 0 hI).hom =
    k.map (F.map c') ≫ (sectionComparison X K n 0 (restrictedAmbientOpenComplex_flasque X U)).hom ≫ _
  rw [← k.map_comp_assoc,h₁,k.map_comp_assoc,k.map_comp_assoc]
  rw [h₂]
  exact congrArg (k.map (F.map c') ≫ ·) h₃

#print axioms ordinaryLocalizationOpenGlobalIso_injective

private abbrev r {X : TopCat.{0}} (U : Opens X) := U.isOpenEmbedding.sheafPullback Ab
local instance locOpenPullbackAdd {X : TopCat.{0}} (U : Opens X) : (r U).Additive :=
  OpenRestriction.TopCat.openSheafRestriction_additive X U

private theorem openRestrictionQ_map_eq {X : TopCat.{0}} (U : Opens X)
    {K L : CochainComplex.Plus (A X)} (f g : K ⟶ L) (h : (Q X).map f = (Q X).map g) :
    (Q (Y U)).map ((r U).mapCochainComplexPlus.map f) =
      (Q (Y U)).map ((r U).mapCochainComplexPlus.map g) := by
  let F := r U
  let ψ := F.rightDerivedFunctorPlusUnit
  let D := F.rightDerivedFunctorPlus
  let : PreservesFiniteLimits F := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteLimits X U
  let : PreservesFiniteColimits F := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteColimits X U
  let : IsIso (ψ.app L) := isIso_rightDerivedUnit_of_exact F L
  apply (cancel_mono (ψ.app L)).mp
  have hf : (Q (Y U)).map (F.mapCochainComplexPlus.map f) ≫ ψ.app L =
      ψ.app K ≫ D.map ((Q X).map f) := ψ.naturality f
  have hg : (Q (Y U)).map (F.mapCochainComplexPlus.map g) ≫ ψ.app L =
      ψ.app K ≫ D.map ((Q X).map g) := ψ.naturality g
  exact hf.trans ((congrArg (fun t => ψ.app K ≫ D.map t) h).trans hg.symm)

private theorem openPushPullQ_map_eq {X : TopCat.{0}} (U : Opens X)
    {K L : CochainComplex.Plus (A X)} (f g : K ⟶ L) (h : (Q X).map f = (Q X).map g)
    [L.obj.IsStrictlyGE 0] (hL : ∀ n, (L.obj.X n).IsFlasque) :
    (Q X).map ((R X U).mapCochainComplexPlus.map f) =
      (Q X).map ((R X U).mapCochainComplexPlus.map g) := by
  let J := (r U).mapCochainComplexPlus
  let F := P U
  let D := F.rightDerivedFunctorPlus
  let ψ := F.rightDerivedFunctorPlusUnit
  have hL' (n : ℤ) : ((J.obj L).obj.X n).IsFlasque := by
    exact @OpenRestriction.TopCat.openSheafRestriction_isFlasque X U (L.obj.X n) (hL n)
  let : (J.obj L).obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((r U).mapHomologicalComplex (.up ℤ)).obj L.obj) 0
    infer_instance
  let : IsIso (ψ.app (J.obj L)) := openPushforwardUnit_isIso_of_flasque U (J.obj L) 0 hL'
  apply (cancel_mono (ψ.app (J.obj L))).mp
  change (Q X).map (F.mapCochainComplexPlus.map (J.map f)) ≫ ψ.app (J.obj L) =
    (Q X).map (F.mapCochainComplexPlus.map (J.map g)) ≫ ψ.app (J.obj L)
  have hf : (Q X).map (F.mapCochainComplexPlus.map (J.map f)) ≫ ψ.app (J.obj L) =
    ψ.app (J.obj K) ≫ D.map ((Q (Y U)).map (J.map f)) := ψ.naturality (J.map f)
  have hg : (Q X).map (F.mapCochainComplexPlus.map (J.map g)) ≫ ψ.app (J.obj L) =
    ψ.app (J.obj K) ≫ D.map ((Q (Y U)).map (J.map g)) := ψ.naturality (J.map g)
  exact hf.trans ((congrArg (fun t => ψ.app (J.obj K) ≫ D.map t) (openRestrictionQ_map_eq U f g h)).trans hg.symm)

private theorem openPushPull_flasque {X : TopCat.{0}} (U : Opens X) (K : CochainComplex.Plus (A X))
    (hK : ∀ j, (K.obj.X j).IsFlasque) (n : ℤ) :
    (((R X U).mapCochainComplexPlus.obj K).obj.X n).IsFlasque := by
  let : (K.obj.X n).IsFlasque := hK n
  let h := OpenRestriction.TopCat.openSheafRestriction_isFlasque X U (K.obj.X n)
  change ((P U).obj ((r U).obj (K.obj.X n))).IsFlasque
  exact ⟨fun j => h.epi ((Opens.map U.inclusion').op.map j)⟩

/-- On the sections on the actual open, maps of flasque complexes
with the same derived morphism induce the same cohomology maps. -/
theorem openRestrictedSectionMap_eq {X : TopCat.{0}} (U : Opens X)
    {K L : CochainComplex.Plus (A X)} (f g : K ⟶ L) (h : (Q X).map f = (Q X).map g)
    [K.obj.IsStrictlyGE 0] [L.obj.IsStrictlyGE 0]
    (hK : ∀ n, (K.obj.X n).IsFlasque) (hL : ∀ n, (L.obj.X n).IsFlasque) (n : ℤ) :
    homologyMap (((Γ X).mapCochainComplexPlus.map ((R X U).mapCochainComplexPlus.map f)).hom) n =
      homologyMap (((Γ X).mapCochainComplexPlus.map ((R X U).mapCochainComplexPlus.map g)).hom) n := by
  let R₀ := (R X U).mapCochainComplexPlus
  let hf := openPushPull_flasque U K hK
  let hg := openPushPull_flasque U L hL
  let : (R₀.obj K).obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((R X U).mapHomologicalComplex (.up ℤ)).obj K.obj) 0
    infer_instance
  let : (R₀.obj L).obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((R X U).mapHomologicalComplex (.up ℤ)).obj L.obj) 0
    infer_instance
  let h₁ := flasqueSectionComparison_naturality (R₀.map f) n 0 hf hg
  let h₂ := flasqueSectionComparison_naturality (R₀.map g) n 0 hf hg
  have hq := openPushPullQ_map_eq U f g h hL
  let z := sectionComparison X (R₀.obj K) n 0 hf
  apply (cancel_epi z.hom).mp
  rw [← h₁,← h₂]
  exact congrArg (fun t => (G X ⋙ H n).map t ≫ (sectionComparison X (R₀.obj L) n 0 hg).hom) hq

#print axioms openRestrictedSectionMap_eq

private abbrev Ev (X : TopCat.{0}) (U : Opens X) := supportEvaluation X U
local instance locOpenEvalAdd (X : TopCat.{0}) (U : Opens X) : (Ev X U).Additive := ⟨by intros; rfl⟩

/-- The sections of the open restriction, pushed to the ambient space,
are precisely the sections of the original sheaf on the given open. -/
def openRestrictedGlobalSectionsIso (X : TopCat.{0}) (U : Opens X) : R X U ⋙ Γ X ≅ Ev X U := by
  let V := (⊤ : Opens X)
  let u : op (V ⊓ U) ≅ op U := eqToIso (congrArg op (top_inf_eq U))
  let e (K : A X) : (R X U ⋙ Γ X).obj K ≅ (Ev X U).obj K :=
    supportedOutsideIntersectionIso X U V K ≪≫ K.presheaf.mapIso u
  refine NatIso.ofComponents e (fun {K L} m => ?_)
  change m.hom.app _ ≫ (e L).hom = (e K).hom ≫ m.hom.app (op U)
  change m.hom.app _ ≫ (L.presheaf.map _ ≫ L.presheaf.map u.hom) =
    (K.presheaf.map _ ≫ K.presheaf.map u.hom) ≫ m.hom.app (op U)
  rw [← L.presheaf.map_comp,← K.presheaf.map_comp]
  exact (m.hom.naturality _).symm

/-- Restrict global sections to the actual open inside the ambient space. -/
def globalToOpenSections (X : TopCat.{0}) (U : Opens X) : Γ X ⟶ Ev X U :=
  Functor.whiskerLeft (sheafToPresheaf (Opens.grothendieckTopology X) Ab)
    ((evaluation (Opens X)ᵒᵖ Ab).map ((homOfLE (le_top : U ≤ ⊤)).op))

private theorem openRestrictedGlobalSectionsIso_normalized (X : TopCat.{0}) (U : Opens X) (K : A X) :
    (openRestrictedGlobalSectionsIso X U).hom.app K ≫
      (Ev X U).map ((toOpenRestrictionPushforward X U).app K) =
    (globalToOpenSections X U).app ((R X U).obj K) := by
  let V := (⊤ : Opens X)
  let e₀ := supportedOutsideIntersectionIso X U V K
  let e₁ := supportedOutsideIntersectionIso X U U K
  let e := (openRestrictedGlobalSectionsIso X U).app K
  let ι := toOpenRestrictionPushforward X U
  let p : op (V ⊓ U) ≅ op U := eqToIso (congrArg op (top_inf_eq U))
  let f := K.presheaf
  have h₁ : (Ev X U).map (ι.app K) ≫ e₁.hom =
    f.map (homOfLE (inf_le_left : U ⊓ U ≤ U)).op :=
    FlasqueSections.TopCat.Sheaf.toOpenRestrictionPushforward_intersection X U U K
  have hρ : (globalToOpenSections X U).app ((R X U).obj K) ≫ e₁.hom =
    e₀.hom ≫ f.map (homOfLE (inf_le_inf_right U (le_top : U ≤ V))).op := by
    change f.map _ ≫ f.map _ = f.map _ ≫ f.map _
    rw [← f.map_comp,← f.map_comp]
    exact congrArg f.map (Subsingleton.elim _ _)
  apply (cancel_mono e₁.hom).mp
  rw [Category.assoc,h₁,hρ]
  change (e₀.hom ≫ f.map p.hom) ≫ f.map _ = e₀.hom ≫ f.map _
  rw [Category.assoc,← f.map_comp]
  exact congrArg (fun a => e₀.hom ≫ f.map a) (Subsingleton.elim _ _)

/-- The two routes from a restricted ambient complex to open sections
of a second complex agree at the level of cochains. -/
theorem openRestrictedSectionMap_readout {X : TopCat.{0}} (U : Opens X)
    {K I L : CochainComplex (A X) ℤ} (f : K ⟶ I)
    (b : ((R X U).mapHomologicalComplex (.up ℤ)).obj I ⟶ L) :
    let G₀ := (Γ X).mapHomologicalComplex (.up ℤ)
    let R₀ := (R X U).mapHomologicalComplex (.up ℤ)
    let E₀ := (Ev X U).mapHomologicalComplex (.up ℤ)
    let a := (NatIso.mapHomologicalComplex (openRestrictedGlobalSectionsIso X U) (.up ℤ)).hom
    let j := (globalToOpenSections X U).mapHomologicalComplex (.up ℤ)
    let ι := (toOpenRestrictionPushforward X U).mapHomologicalComplex (.up ℤ)
    G₀.map (R₀.map f) ≫ G₀.map b ≫ j.app L = a.app K ≫ E₀.map (f ≫ ι.app I ≫ b) := by
  intro G₀ R₀ E₀ a j ι
  have h : j.app (R₀.obj I) = a.app I ≫ E₀.map (ι.app I) := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact (openRestrictedGlobalSectionsIso_normalized X U (I.X n)).symm
  have hb : G₀.map b ≫ j.app L = j.app (R₀.obj I) ≫ E₀.map b := j.naturality b
  have hf : G₀.map (R₀.map f) ≫ a.app I = a.app K ≫ E₀.map f := a.naturality f
  rw [hb,h]
  simp only [E₀.map_comp,Category.assoc,reassoc_of% hf]

#print axioms openRestrictedSectionMap_readout

/-- Equality in the ambient derived category can be evaluated on the
actual open sections of flasque models. -/
theorem openSectionMap_eq {X : TopCat.{0}} (U : Opens X)
    {K L : CochainComplex.Plus (A X)} (f g : K ⟶ L) (h : (Q X).map f = (Q X).map g)
    [K.obj.IsStrictlyGE 0] [L.obj.IsStrictlyGE 0]
    (hK : ∀ n, (K.obj.X n).IsFlasque) (hL : ∀ n, (L.obj.X n).IsFlasque) (n : ℤ) :
    homologyMap (((Ev X U).mapHomologicalComplex (.up ℤ)).map f.hom) n =
      homologyMap (((Ev X U).mapHomologicalComplex (.up ℤ)).map g.hom) n := by
  let K₀ := (Γ X).mapHomologicalComplex (.up ℤ)
  let L₀ := (R X U).mapHomologicalComplex (.up ℤ)
  let M := (Ev X U).mapHomologicalComplex (.up ℤ)
  let e := (NatIso.mapHomologicalComplex (openRestrictedGlobalSectionsIso X U) (.up ℤ)).hom
  have hf : K₀.map (L₀.map f.hom) ≫ e.app L.obj = e.app K.obj ≫ M.map f.hom :=
    e.naturality f.hom
  have hg : K₀.map (L₀.map g.hom) ≫ e.app L.obj = e.app K.obj ≫ M.map g.hom :=
    e.naturality g.hom
  let a := (NatIso.mapHomologicalComplex (openRestrictedGlobalSectionsIso X U) (.up ℤ)).app K.obj
  let H₀ := homologyFunctor Ab (.up ℤ) n
  apply (cancel_epi (H₀.mapIso a).hom).mp
  have hv : homologyMap (K₀.map (L₀.map f.hom)) n = homologyMap (K₀.map (L₀.map g.hom)) n :=
    openRestrictedSectionMap_eq U f g h hK hL n
  change homologyMap (e.app K.obj) n ≫ homologyMap (M.map f.hom) n =
    homologyMap (e.app K.obj) n ≫ homologyMap (M.map g.hom) n
  rw [← homologyMap_comp,← homologyMap_comp,← hf,← hg,homologyMap_comp,homologyMap_comp,hv]

#print axioms openSectionMap_eq

end
end MumfordUpstream.ComplexSupportInjective
