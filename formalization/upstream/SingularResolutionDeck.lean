import MumfordUpstream.SingularAugmentationNaturality
import MumfordUpstream.FlasqueSupportNormalization
import MumfordUpstream.SupportPushforwardNaturality
import OAI.Algebra.Homology.MapExtend
import OAI.AlgebraicTopology.Support.SingularFlasqueModel
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! # The geometric deck pullback on the singular and injective resolutions -/

namespace MumfordUpstream.SingularResolutionDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open OAI.AlgebraicTopology OAI.AlgebraicTopology.Singular OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf
open MumfordUpstream.SingularAugmentationNaturality
open MumfordUpstream.FlasqueSupportNormalization
open MumfordUpstream.SupportPushforwardNaturality
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Cst (X : TopCat.{0}) :=
  (constantSheaf (Opens.grothendieckTopology X) Ab).obj (AddCommGrpCat.of ℚ)
private abbrev inj (X : TopCat.{0}) :=
  Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)

local instance addSheafDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _

local instance pushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (TopCat.Sheaf.pushforward Ab f).Additive where
  map_add := by intros; rfl

private def pushforwardEquivalence {X Y : TopCat.{0}} (e : X ≅ Y) : ASh X ≌ ASh Y :=
  CategoryTheory.Equivalence.mk (TopCat.Sheaf.pushforward Ab e.hom) (TopCat.Sheaf.pushforward Ab e.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.inv_hom_id))

variable {X Y : TopCat.{0}} (e : X ≅ Y)

private abbrev P := TopCat.Sheaf.pushforward Ab e.hom
private abbrev Pc := (P e).mapHomologicalComplex (.up ℕ)

private instance : (P e).IsEquivalence := (pushforwardEquivalence e).isEquivalence_functor

private def constantCochainPullback : (CochainComplex.single₀ (ASh Y)).obj (Cst Y) ⟶
    (Pc e).obj ((CochainComplex.single₀ (ASh X)).obj (Cst X)) :=
  (CochainComplex.single₀ _).map (constantRestriction e.hom (AddCommGrpCat.of ℚ)) ≫
    (((singleMapHomologicalComplex (P e) (.up ℕ) 0).app (Cst X))).inv

private theorem injectiveDeckTerm (n : ℕ) : Injective (((Pc e).obj (inj X).cocomplex).X n) := by
  change Injective ((P e).obj ((inj X).cocomplex.X n))
  let : (P e).PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_isEquivalence
  exact Functor.PreservesInjectiveObjects.injective_obj ((inj X).injective n)

private instance monoAugmentation (T : TopCat.{0}) : Mono (inj T).ι :=
  HomologicalComplex.mono_of_mono_f _ (fun _ => inferInstance)

/-- A lift of the actual constant-sheaf pullback to the chosen injective resolutions. -/
def injectiveDeckPullback : (inj Y).cocomplex ⟶ (Pc e).obj (inj X).cocomplex := by
  let a := (inj Y).ι
  let r := constantCochainPullback e ≫ (Pc e).map (inj X).ι
  exact OAI.Algebra.Homology.LiftToInjective.CochainComplex.liftToInjectiveNat a r (injectiveDeckTerm e)

private theorem injectiveDeckPullback_aug :
    (inj Y).ι ≫ injectiveDeckPullback e = constantCochainPullback e ≫ (Pc e).map (inj X).ι := by
  unfold injectiveDeckPullback
  exact Sheaf.OpenInjectiveTo.CochainComplex.comp_liftToInjectiveNat (inj Y).ι
    (constantCochainPullback e ≫ (Pc e).map (inj X).ι) (injectiveDeckTerm e)

private abbrev singularAug (T : TopCat.{0}) := SheafCochain.constantsToSingularCochainSheafComplex ℚ T
private abbrev singularDeckPullback := SheafCochainRestriction.singularRestrictionSheafComplex ℚ e.hom

private def natExtensionFunctor {D : Type*} [Category D] [Abelian D] :
    CochainComplex D ℕ ⥤ CochainComplex.Plus D where
  obj K := ⟨K.extend ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩
  map f := ⟨extendMap f ComplexShape.embeddingUpNat⟩
  map_id K := by
    apply (CochainComplex.Plus.ι D).map_injective
    exact (ComplexShape.embeddingUpNat.extendFunctor D).map_id K
  map_comp f g := by
    apply (CochainComplex.Plus.ι D).map_injective
    exact (ComplexShape.embeddingUpNat.extendFunctor D).map_comp f g

private abbrev derivedNatComplex {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D] :
    CochainComplex D ℕ ⥤ DerivedCategory.Plus D := natExtensionFunctor ⋙ DerivedCategory.Plus.Q

private theorem derivedNatComplex_map_isIso {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D]
    {L K : CochainComplex D ℕ} (f : L ⟶ K) [QuasiIso f] : IsIso (derivedNatComplex.map f) := by
  let q := DerivedCategory.Plus.Q (C := D)
  let m : (⟨L.extend ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩ : CochainComplex.Plus D) ⟶
      ⟨K.extend ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩ := ⟨extendMap f ComplexShape.embeddingUpNat⟩
  exact Localization.inverts q (CochainComplex.Plus.quasiIso D) m ((quasiIso_extendMap_iff f _).mpr inferInstance)

private abbrev HasContractibleBasis (T : TopCat.{0}) :=
  ∀ (x : T) (V : Opens T), x ∈ V → ∃ W : Opens T, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V

/-- The two actual geometric pullbacks commute with the chosen comparison between
singular and injective resolutions, after localization to the derived category. -/
theorem singularToInjectiveDeck_square (hX : HasContractibleBasis X) (hY : HasContractibleBasis Y) :
    let f := SingularFlasqueModel.Singular.singularToConstantInjectiveResolution X hX
    let g := SingularFlasqueModel.Singular.singularToConstantInjectiveResolution Y hY
    let Q := derivedNatComplex (D := ASh Y)
    Q.map g ≫ Q.map (injectiveDeckPullback e) = Q.map (singularDeckPullback e) ≫ Q.map ((Pc e).map f) := by
  let f := SingularFlasqueModel.Singular.singularToConstantInjectiveResolution X hX
  let g := SingularFlasqueModel.Singular.singularToConstantInjectiveResolution Y hY
  let Q := derivedNatComplex (D := ASh Y)
  let a := singularAug Y
  let : QuasiIso a :=
    SheafCochainResolution.constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℚ hY
  let : IsIso (Q.map a) := derivedNatComplex_map_isIso a
  have h₁ : a ≫ g = (inj Y).ι :=
    SingularFlasqueModel.Singular.constants_comp_singularToConstantInjectiveResolution Y hY
  have h₂ : singularAug X ≫ f = (inj X).ι :=
    SingularFlasqueModel.Singular.constants_comp_singularToConstantInjectiveResolution X hX
  have h₃ : a ≫ singularDeckPullback e = constantCochainPullback e ≫ (Pc e).map (singularAug X) :=
    singularCochainAugmentation_pullback e.hom
  have h : a ≫ (g ≫ injectiveDeckPullback e) = a ≫ (singularDeckPullback e ≫ (Pc e).map f) := by
    rw [← Category.assoc, h₁, injectiveDeckPullback_aug, ← Category.assoc, h₃, Category.assoc,
      ← (Pc e).map_comp, h₂]
  let z := asIso (Q.map a)
  let b := injectiveDeckPullback e
  let u := singularDeckPullback e
  let v := (Pc e).map f
  let L := Q.map g ≫ Q.map b
  let R := Q.map u ≫ Q.map v
  have hg : Q.map (a ≫ (g ≫ b)) = z.hom ≫ L :=
    (Q.map_comp a (g ≫ b)).trans (congrArg (Q.map a ≫ ·) (Q.map_comp g b))
  have hu : Q.map (a ≫ (u ≫ v)) = z.hom ≫ R :=
    (Q.map_comp a (u ≫ v)).trans (congrArg (Q.map a ≫ ·) (Q.map_comp u v))
  have hv : z.hom ≫ L = z.hom ≫ R := hg.symm.trans ((congrArg Q.map h).trans hu)
  calc
    L = z.inv ≫ z.hom ≫ L := (z.inv_hom_id_assoc L).symm
    _ = z.inv ≫ z.hom ≫ R := congrArg (z.inv ≫ ·) hv
    _ = R := z.inv_hom_id_assoc R

/-- The same comparison square holds after applying the actual support functor.
The post-pushforward injective complex supplies the flasque target required
to apply the localized support map. -/
theorem supportedSingularToInjectiveDeck_square (V : Opens Y) (hX : HasContractibleBasis X) (hY : HasContractibleBasis Y) :
    let f := SingularFlasqueModel.Singular.singularToConstantInjectiveResolution X hX
    let g := SingularFlasqueModel.Singular.singularToConstantInjectiveResolution Y hY
    let E := natExtensionFunctor (D := ASh Y)
    let Q := DerivedCategory.Plus.Q (C := ASh Y)
    let S := (DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside Y V).mapCochainComplexPlus
    Q.map (S.map (E.map (g ≫ injectiveDeckPullback e))) =
      Q.map (S.map (E.map (singularDeckPullback e ≫ (Pc e).map f))) := by
  let E := natExtensionFunctor (D := ASh Y)
  let Q := DerivedCategory.Plus.Q (C := ASh Y)
  let L := E.obj ((Pc e).obj (inj X).cocomplex)
  let : L.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((Pc e).obj (inj X).cocomplex).extend ComplexShape.embeddingUpNat) 0
    infer_instance
  have hL (n : ℤ) : (L.obj.X n).IsFlasque := by
    let : Injective (L.obj.X n) := OAI.Algebra.Homology.LiftToInjective.CochainComplex.injective_extend_nat
      ((Pc e).obj (inj X).cocomplex) (injectiveDeckTerm e) n
    exact Sheaf.InjectiveFlasque.TopCat.injective_isFlasque Y _
  dsimp only
  apply localized_supportMap_eq Y V 0 hL
  let T := derivedNatComplex (D := ASh Y)
  let g := SingularFlasqueModel.Singular.singularToConstantInjectiveResolution Y hY
  let f := SingularFlasqueModel.Singular.singularToConstantInjectiveResolution X hX
  change T.map (g ≫ injectiveDeckPullback e) = T.map (singularDeckPullback e ≫ (Pc e).map f)
  exact (T.map_comp _ _).trans ((singularToInjectiveDeck_square e hX hY).trans (T.map_comp _ _).symm)

private abbrev Sᵧ (V : Opens Y) := (sheafSectionsSupportedOutside Y V).mapCochainComplexPlus
private abbrev Sₓ (V : Opens Y) := (sheafSectionsSupportedOutside X ((Opens.map e.hom).obj V)).mapCochainComplexPlus
private abbrev Pplus := (P e).mapCochainComplexPlus
private abbrev Ext {T : TopCat.{0}} := natExtensionFunctor (D := ASh T)

private def supportTransport (V : Opens Y) (T : CochainComplex (ASh X) ℕ) :
    (Sᵧ V).obj (Ext.obj ((Pc e).obj T)) ≅ (Pplus e).obj ((Sₓ e V).obj (Ext.obj T)) := by
  let t := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (P e) T ComplexShape.embeddingUpNat
  let s := (NatIso.mapHomologicalComplex (supportPushforwardNatIso e.hom V) (.up ℤ)).app (Ext.obj T).obj
  let v : Ext.obj ((Pc e).obj T) ≅ (Pplus e).obj (Ext.obj T) :=
    (CochainComplex.Plus.fullyFaithfulι (ASh Y)).preimageIso t.symm
  let w : (Sᵧ V).obj ((Pplus e).obj (Ext.obj T)) ≅ (Pplus e).obj ((Sₓ e V).obj (Ext.obj T)) :=
    (CochainComplex.Plus.fullyFaithfulι (ASh Y)).preimageIso s
  exact (Sᵧ V).mapIso v ≪≫ w

private theorem supportTransport_naturality (V : Opens Y) {T W : CochainComplex (ASh X) ℕ} (f : T ⟶ W) :
    (Sᵧ V).map (Ext.map ((Pc e).map f)) ≫ (supportTransport e V W).hom =
      (supportTransport e V T).hom ≫ (Pplus e).map ((Sₓ e V).map (Ext.map f)) := by
  let Z := ComplexShape.embeddingUpNat
  let t := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (P e) T Z
  let w := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (P e) W Z
  let S := (sheafSectionsSupportedOutside Y V).mapHomologicalComplex (.up ℤ)
  let R := (sheafSectionsSupportedOutside X ((Opens.map e.hom).obj V)).mapHomologicalComplex (.up ℤ)
  let N := NatIso.mapHomologicalComplex (supportPushforwardNatIso e.hom V) (.up ℤ)
  let D := (P e).mapHomologicalComplex (.up ℤ)
  let k := extendMap f Z
  let j := extendMap ((Pc e).map f) Z
  have hE : j ≫ w.inv = t.inv ≫ D.map k := by
    apply (cancel_mono w.hom).1
    have hE := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso_naturality (P e) T Z f
    calc
      _ = j := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = t.inv ≫ (t.hom ≫ j) := (t.inv_hom_id_assoc j).symm
      _ = t.inv ≫ (D.map k ≫ w.hom) := congrArg (t.inv ≫ ·) hE.symm
      _ = _ := (Category.assoc _ _ _).symm
  have hn : S.map (D.map k) ≫ N.hom.app (W.extend Z) = N.hom.app (T.extend Z) ≫ D.map (R.map k) :=
    N.hom.naturality k
  apply (CochainComplex.Plus.ι (ASh Y)).map_injective
  change S.map j ≫ (S.map w.inv ≫ N.hom.app (W.extend Z)) =
    (S.map t.inv ≫ N.hom.app (T.extend Z)) ≫ D.map (R.map k)
  calc
    _ = S.map (j ≫ w.inv) ≫ N.hom.app (W.extend Z) := (S.map_comp_assoc _ _ _).symm
    _ = S.map (t.inv ≫ D.map k) ≫ N.hom.app (W.extend Z) :=
      congrArg (fun k' => S.map k' ≫ N.hom.app (W.extend Z)) hE
    _ = S.map t.inv ≫ (S.map (D.map k) ≫ N.hom.app (W.extend Z)) := S.map_comp_assoc _ _ _
    _ = S.map t.inv ≫ (N.hom.app (T.extend Z) ≫ D.map (R.map k)) := congrArg (S.map t.inv ≫ ·) hn
    _ = _ := (Category.assoc _ _ _).symm

/-- Pullback of the chosen injective model with support in the actual inverse image. -/
def supportedInjectiveDeckPullback (V : Opens Y) :
    (Sᵧ V).obj (Ext.obj (inj Y).cocomplex) ⟶
      (Pplus e).obj ((Sₓ e V).obj (Ext.obj (inj X).cocomplex)) :=
  (Sᵧ V).map (Ext.map (injectiveDeckPullback e)) ≫ (supportTransport e V (inj X).cocomplex).hom

/-- The geometric singular cochain pullback on supported complexes. -/
def supportedSingularDeckPullback (V : Opens Y) :
    (Sᵧ V).obj (Ext.obj (SheafCochain.singularCochainSheafComplex ℚ Y)) ⟶
      (Pplus e).obj ((Sₓ e V).obj (Ext.obj (SheafCochain.singularCochainSheafComplex ℚ X))) :=
  (Sᵧ V).map (Ext.map (singularDeckPullback e)) ≫
    (supportTransport e V (SheafCochain.singularCochainSheafComplex ℚ X)).hom

/-- The supported singular-to-injective quasi-isomorphism intertwines the two
geometric pullbacks in the derived category, including the support transport. -/
theorem supportedDeckPullback_square (V : Opens Y) (hX : HasContractibleBasis X) (hY : HasContractibleBasis Y) :
    let Q := DerivedCategory.Plus.Q (C := ASh Y)
    let f := (Sₓ e V).map (Ext.map (SingularFlasqueModel.Singular.singularToConstantInjectiveResolution X hX))
    let g := (Sᵧ V).map (Ext.map (SingularFlasqueModel.Singular.singularToConstantInjectiveResolution Y hY))
    Q.map g ≫ Q.map (supportedInjectiveDeckPullback e V) =
      Q.map (supportedSingularDeckPullback e V) ≫ Q.map ((Pplus e).map f) := by
  let Q := DerivedCategory.Plus.Q (C := ASh Y)
  let f := SingularFlasqueModel.Singular.singularToConstantInjectiveResolution X hX
  let g := SingularFlasqueModel.Singular.singularToConstantInjectiveResolution Y hY
  let S := Ext (T := Y) ⋙ Sᵧ V ⋙ Q
  let a := singularDeckPullback e
  let b := injectiveDeckPullback e
  let p := (supportTransport e V (inj X).cocomplex).hom
  let q := (supportTransport e V (SheafCochain.singularCochainSheafComplex ℚ X)).hom
  let r := (Pplus e).map ((Sₓ e V).map (Ext.map f))
  have h₁ : S.map (g ≫ b) = S.map (a ≫ (Pc e).map f) := supportedSingularToInjectiveDeck_square e V hX hY
  have h₂ : (Sᵧ V).map (Ext.map ((Pc e).map f)) ≫ p = q ≫ r := supportTransport_naturality e V f
  change S.map g ≫ Q.map ((Sᵧ V).map (Ext.map b) ≫ p) = Q.map ((Sᵧ V).map (Ext.map a) ≫ q) ≫ Q.map r
  calc
    _ = S.map g ≫ S.map b ≫ Q.map p := congrArg (S.map g ≫ ·) (Q.map_comp _ _)
    _ = S.map (g ≫ b) ≫ Q.map p := (S.map_comp_assoc _ _ _).symm
    _ = S.map (a ≫ (Pc e).map f) ≫ Q.map p := congrArg (· ≫ Q.map p) h₁
    _ = S.map a ≫ S.map ((Pc e).map f) ≫ Q.map p := S.map_comp_assoc _ _ _
    _ = S.map a ≫ Q.map ((Sᵧ V).map (Ext.map ((Pc e).map f)) ≫ p) :=
      congrArg (S.map a ≫ ·) (Q.map_comp _ _).symm
    _ = S.map a ≫ Q.map (q ≫ r) := congrArg (fun x => S.map a ≫ Q.map x) h₂
    _ = S.map a ≫ Q.map q ≫ Q.map r := congrArg (S.map a ≫ ·) (Q.map_comp _ _)
    _ = _ := (Q.map_comp_assoc _ _ _).symm

private theorem constantRestriction_isIso_of_eq_id {T : TopCat.{0}} (f : T ⟶ T)
    (hf : f = 𝟙 T) (A : Ab) : IsIso (constantRestriction f A) := by
  subst f
  rw [constantRestriction_id]
  infer_instance

/-- A homeomorphism induces an isomorphism on the constant coefficient sheaf. -/
theorem homeomorphism_constantRestriction_isIso (A : Ab) :
    IsIso (constantRestriction e.hom A) := by
  let F := P e
  let G := P e.symm
  let a := constantRestriction e.hom A
  let b := constantRestriction e.inv A
  have hF : IsIso (a ≫ F.map b) := by
    rw [← constantRestriction_comp]
    exact constantRestriction_isIso_of_eq_id _ e.inv_hom_id A
  have hG : IsIso (b ≫ G.map a) := by
    exact (constantRestriction_comp e.hom e.inv A) ▸
      constantRestriction_isIso_of_eq_id _ e.hom_inv_id A
  have : Mono a := mono_of_mono a (F.map b)
  have ha : Epi (G.map a) := epi_of_epi b (G.map a)
  have : Epi a := G.epi_of_epi_map ha
  exact isIso_of_mono_of_epi a

/-- Pullback of the injective resolution along a homeomorphism is a quasi-isomorphism. -/
theorem injectiveDeckPullback_quasiIso : QuasiIso (injectiveDeckPullback e) := by
  let a := (inj Y).ι
  let b := (inj X).ι
  let d := (Pc e).map b
  let c := constantCochainPullback e
  have : IsIso (constantRestriction e.hom (AddCommGrpCat.of ℚ)) :=
    homeomorphism_constantRestriction_isIso e _
  have : IsIso c := by
    dsimp only [c, constantCochainPullback]
    infer_instance
  have : QuasiIso b := (inj X).quasiIso
  have : QuasiIso d := quasiIso_map_of_preservesHomology b (P e)
  have : QuasiIso a := (inj Y).quasiIso
  have : QuasiIso (a ≫ injectiveDeckPullback e) := by
    rw [injectiveDeckPullback_aug]
    exact quasiIso_comp c d
  exact quasiIso_of_comp_left a _

/-- The actual supported injective pullback along a homeomorphism of pairs is
a quasi-isomorphism of the complexes defining derived support. -/
theorem supportedInjectiveDeckPullback_quasiIso (V : Opens Y) :
    QuasiIso (supportedInjectiveDeckPullback e V).hom := by
  let a := injectiveDeckPullback e
  let K := (inj Y).cocomplex.extend ComplexShape.embeddingUpNat
  let L := ((Pc e).obj (inj X).cocomplex).extend ComplexShape.embeddingUpNat
  let b : K ⟶ L := extendMap a ComplexShape.embeddingUpNat
  have : QuasiIso b := (quasiIso_extendMap_iff a _).mpr (injectiveDeckPullback_quasiIso e)
  have : CochainComplex.IsStrictlyGE K 0 := inferInstance
  have : CochainComplex.IsStrictlyGE L 0 := inferInstance
  have hK : ∀ n, (K.X n).IsFlasque :=
    Sheaf.FlasqueExtendNat.TopCat.extendNat_term_isFlasque (inj Y).cocomplex (fun n => by
      let : Injective ((inj Y).cocomplex.X n) := (inj Y).injective n
      exact Sheaf.InjectiveFlasque.TopCat.injective_isFlasque Y _)
  have hL : ∀ n, (L.X n).IsFlasque :=
    Sheaf.FlasqueExtendNat.TopCat.extendNat_term_isFlasque ((Pc e).obj (inj X).cocomplex) (fun n => by
      let : Injective (((Pc e).obj (inj X).cocomplex).X n) := injectiveDeckTerm e n
      exact Sheaf.InjectiveFlasque.TopCat.injective_isFlasque Y _)
  let F := (sheafSectionsSupportedOutside Y V).mapHomologicalComplex (.up ℤ)
  have : QuasiIso (F.map b) :=
    FlasqueComparison.TopCat.Sheaf.sheafSectionsSupportedOutside_map_quasiIso_of_flasque Y V b 0 0 hK hL
  let q := (supportTransport e V (inj X).cocomplex).hom
  have : IsIso q.hom := by
    change IsIso ((CochainComplex.Plus.ι (ASh Y)).map q)
    infer_instance
  change QuasiIso (F.map b ≫ q.hom)
  exact quasiIso_comp _ _

#print axioms supportedInjectiveDeckPullback_quasiIso
#print axioms singularToInjectiveDeck_square
#print axioms supportedSingularToInjectiveDeck_square
#print axioms supportedDeckPullback_square

end

end MumfordUpstream.SingularResolutionDeck
