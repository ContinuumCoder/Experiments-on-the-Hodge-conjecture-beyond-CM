import MumfordUpstream.RationalOpenGlobalRectangle
import Mumford.RationalLerayEdgeNaturality
import MumfordUpstream.RationalDerivedConstantCochainPullback

/-! The Leray map from a family to an open of its total space over the
same base. Its global normalization is ordinary cohomological
restriction to the open. -/

namespace MumfordUpstream.CurveMarkedOpenLeray

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveDerivedPushforward
open Mumford.RationalLerayEdgeNaturality Mumford.CurveLerayShift Mumford.CurveSheafLifting
open MumfordUpstream.RationalOpenGlobalRectangle
open MumfordUpstream.RationalDerivedConstantCochainPullback MumfordUpstream.RationalResolutionDerivedGlobal

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev QMod := ModuleCat.{0} ℚ
local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory QMod := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) QMod).isRightAdjoint
local instance (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (rationalSheafPushforward f).Additive where
  map_add := by intros; rfl
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (rationalSheafPushforward f).PreservesInjectiveObjects :=
  rationalPushforward_preservesInjectives f

private abbrev Γ := rationalGlobalSections
private abbrev ΓD := derivedRationalGlobalSections
private abbrev C (X : TopCat.{0}) := CochainComplex.Plus (RationalSheaves X)
private abbrev D (X : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves X)
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := RationalSheaves X)
private abbrev QM := DerivedCategory.Plus.Q (C := QMod)
private abbrev P := @rationalSheafPushforward
private abbrev R := @derivedRationalPushforward
private abbrev pc {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).mapCochainComplexPlus
private abbrev β {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlusUnit
private abbrev γ (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlusUnit
private abbrev θ {X Y : TopCat.{0}} (f : X ⟶ Y) := derivedSections_pushforwardIso f
private abbrev α {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  mapCochainComplexPlusCompNatIso (P f) (Γ Y) (rationalGlobalSections_pushforwardIso f)
private abbrev η {U X S : TopCat.{0}} (i : U ⟶ X) (f : X ⟶ S) := rationalSheafPushforwardCompIso i f
private abbrev σ {U X S : TopCat.{0}} (i : U ⟶ X) (f : X ⟶ S) :=
  mapCochainComplexPlusCompNatIso (P i) (P f) (η i f)

variable {U X S : TopCat.{0}} (i : U ⟶ X) (f : X ⟶ S)

private def directImageComp : R i ⋙ R f ≅ R (i ≫ f) :=
  (rightDerivedCompositionIsoOfPreservesInjectives (P i) (P f)).symm ≪≫
    rightDerivedNatIso (η i f)

private theorem directImageComp_unit (K : C U) :
    (β f).app ((pc i).obj K) ≫ (R f).map ((β i).app K) ≫
      (directImageComp i f).hom.app ((Q U).obj K) =
    (Q S).map ((σ i f).hom.app K) ≫ (β (i ≫ f)).app K := by
  exact rightDerivedCompNatIso_normalized (P i) (P f) (η i f) (fun J => by
    let T := (InjectiveObject.ι (RationalSheaves U)).mapCochainComplexPlus.obj J
    let (n : ℤ) : Injective (((pc i).obj T).obj.X n) := by
      change Injective ((P i).obj (J.obj.X n).obj)
      infer_instance
    exact isIso_rightDerivedUnit_of_injective (P f) ((pc i).obj T)) K

private theorem cochainSectionComposition (K : C U) :
    (α f).hom.app ((pc i).obj K) ≫ (α i).hom.app K =
      (Γ S).mapCochainComplexPlus.map ((σ i f).hom.app K) ≫ (α (i ≫ f)).hom.app K := by
  apply (CochainComplex.Plus.ι QMod).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  change ((α f).hom.app ((pc i).obj K)).hom.f n ≫ ((α i).hom.app K).hom.f n =
    (Γ S).map (((σ i f).hom.app K).hom.f n) ≫ ((α (i ≫ f)).hom.app K).hom.f n
  simp only [mapCochainComplexPlusCompNatIso_hom_f]
  exact rationalGlobalSections_pushforwardIso_hom_app_comp i f (K.obj.X n)

private theorem derivedSections_comp_atInjective (K : C U) [∀ n, Injective (K.obj.X n)] :
    (θ f).hom.app ((R i).obj ((Q U).obj K)) ≫ (θ i).hom.app ((Q U).obj K) =
      (ΓD S).map ((directImageComp i f).hom.app ((Q U).obj K)) ≫
        (θ (i ≫ f)).hom.app ((Q U).obj K) := by
  let L := (pc i).obj K
  let M := (pc f).obj L
  let A := (Q U).obj K
  let r := (directImageComp i f).hom.app A
  let a := (β i).app K
  let b := (β f).app L
  let G := ΓD S
  have (n : ℤ) : Injective (L.obj.X n) := by change Injective ((P i).obj (K.obj.X n)); infer_instance
  have (n : ℤ) : Injective (M.obj.X n) := by change Injective ((P f).obj (L.obj.X n)); infer_instance
  let : IsIso a := isIso_rightDerivedUnit_of_injective (P i) K
  let : IsIso b := isIso_rightDerivedUnit_of_injective (P f) L
  let : IsIso ((γ S).app M) := isIso_rightDerivedUnit_of_injective (Γ S) M
  let u := (γ S).app M ≫ G.map b ≫ G.map ((R f).map a)
  have h₁ : u ≫ (θ f).hom.app ((R i).obj A) ≫ (θ i).hom.app A =
      QM.map ((α f).hom.app L ≫ (α i).hom.app K) ≫ (γ U).app K := by
    have ha : G.map ((R f).map a) ≫ (θ f).hom.app ((R i).obj A) =
        (θ f).hom.app ((Q X).obj L) ≫ (ΓD X).map a := (θ f).hom.naturality a
    dsimp only [u]
    calc
      _ = ((γ S).app M ≫ G.map b ≫ (θ f).hom.app ((Q X).obj L)) ≫
          (ΓD X).map a ≫ (θ i).hom.app A := by
        simpa only [Category.assoc] using congrArg
          (fun v => (γ S).app M ≫ G.map b ≫ v ≫ (θ i).hom.app A) ha
      _ = QM.map ((α f).hom.app L) ≫ (γ X).app L ≫ (ΓD X).map a ≫ (θ i).hom.app A := by
        rw [derivedSections_pushforwardIso_unit]; simp only [Category.assoc]
      _ = _ := by rw [QM.map_comp, Category.assoc, derivedSections_pushforwardIso_unit]
  have h₂ : u ≫ G.map r ≫ (θ (i ≫ f)).hom.app A =
      QM.map ((Γ S).mapCochainComplexPlus.map ((σ i f).hom.app K) ≫
        (α (i ≫ f)).hom.app K) ≫ (γ U).app K := by
    have hv := ((γ S).naturality ((σ i f).hom.app K)).symm
    dsimp only [u]
    calc
      _ = (γ S).app M ≫ G.map (b ≫ (R f).map a ≫ r) ≫ (θ (i ≫ f)).hom.app A := by
        simp only [G.map_comp, Category.assoc]
      _ = ((γ S).app M ≫ G.map ((Q S).map ((σ i f).hom.app K))) ≫
          G.map ((β (i ≫ f)).app K) ≫ (θ (i ≫ f)).hom.app A := by
        rw [show b ≫ (R f).map a ≫ r = _ from directImageComp_unit i f K]
        simp only [G.map_comp, Category.assoc]
      _ = _ := by
        rw [show (γ S).app M ≫ G.map ((Q S).map ((σ i f).hom.app K)) = _ from hv]
        rw [QM.map_comp, Category.assoc, Category.assoc, derivedSections_pushforwardIso_unit]
        rfl
  let : Epi u := by dsimp only [u]; infer_instance
  apply (cancel_epi u).mp
  change u ≫ (θ f).hom.app ((R i).obj A) ≫ (θ i).hom.app A =
    u ≫ G.map r ≫ (θ (i ≫ f)).hom.app A
  rw [h₁,h₂,cochainSectionComposition]

private theorem derivedSections_comp (A : D U) :
    (θ f).hom.app ((R i).obj A) ≫ (θ i).hom.app A =
      (ΓD S).map ((directImageComp i f).hom.app A) ≫ (θ (i ≫ f)).hom.app A := by
  let J := (InjectiveObject.ι (RationalSheaves U)).mapCochainComplexPlus
  have : (J ⋙ Q U).EssSurj := (CochainComplex.Plus.localizerMorphism (RationalSheaves U)).essSurj_of_hasRightResolutions (Q U)
  let K := (J ⋙ Q U).objPreimage A
  let e := (J ⋙ Q U).objObjPreimageIso A
  let L : (R i ⋙ R f) ⋙ ΓD S ⟶ ΓD U := (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (R i) (θ f).hom ≫ (θ i).hom
  let M : (R i ⋙ R f) ⋙ ΓD S ⟶ ΓD U :=
    Functor.whiskerRight (directImageComp i f).hom _ ≫ (θ (i ≫ f)).hom
  have hL (A' : D U) : L.app A' = (θ f).hom.app ((R i).obj A') ≫ (θ i).hom.app A' := by
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _
  have hM (A' : D U) : M.app A' =
      (ΓD S).map ((directImageComp i f).hom.app A') ≫ (θ (i ≫ f)).hom.app A' := rfl
  have hK : L.app ((J ⋙ Q U).obj K) = M.app ((J ⋙ Q U).obj K) := by
    have (n : ℤ) : Injective ((J.obj K).obj.X n) := (K.obj.X n).property
    rw [hL,hM]
    exact derivedSections_comp_atInjective i f (J.obj K)
  have hA : L.app A = M.app A := by
    let F := (R i ⋙ R f) ⋙ ΓD S
    apply (cancel_epi (F.mapIso e).hom).mp
    exact (L.naturality e.hom).trans ((congrArg (· ≫ (ΓD U).map e.hom) hK).trans (M.naturality e.hom).symm)
  exact (hL A).symm.trans (hA.trans (hM A))

/-- The actual coefficient map obtained by restricting the source of a
family to an open over the same base. -/
def sourceRestriction : directImageConstant f ⟶ directImageConstant (i ≫ f) :=
  (R f).map (derivedConstantRestriction i) ≫ (directImageComp i f).hom.app (constantRationalComplex U)

variable (J : InjectiveResolution (constantRationalSheaf X))
  (I : InjectiveResolution (constantRationalSheaf U))

/-- The cochain model for the actual coefficient restriction is
pushforward of the pulled cochain map over the original base. -/
def sourceRestrictionCochain :
    (pc f).obj (injectiveResolutionPlus J) ⟶ (pc (i ≫ f)).obj (injectiveResolutionPlus I) :=
  (pc f).map (integerCochainPullback i I J) ≫ (σ i f).hom.app (injectiveResolutionPlus I)

/-- Identify the cochain complex obtained by pushing the chosen
injective resolution with the canonical derived direct image. -/
def directImageFromInjectives {A B : TopCat.{0}} (x : A ⟶ B)
    (L : InjectiveResolution (constantRationalSheaf A)) :
    (Q B).obj ((pc x).obj (injectiveResolutionPlus L)) ⟶ directImageConstant x :=
  (β x).app (injectiveResolutionPlus L) ≫ (R x).map (injectiveResolutionToSingle L).hom

/-- The cochain map above represents the existing canonical morphism
of higher direct images, with the original augmentations. -/
theorem sourceRestriction_cochainModel :
    (Q S).map (sourceRestrictionCochain i f J I) ≫ directImageFromInjectives (i ≫ f) I =
      directImageFromInjectives f J ≫ sourceRestriction i f := by
  let K := injectiveResolutionPlus I
  let L := injectiveResolutionPlus J
  let a := (injectiveResolutionToSingle I).hom
  let b := (injectiveResolutionToSingle J).hom
  let d := integerCochainPullback i I J
  let r := (directImageComp i f).hom
  let F := R f
  have hd : (Q X).map d ≫ (β i).app K ≫ (R i).map a = b ≫ derivedConstantRestriction i :=
    derivedConstantRestriction_model i I J
  have hn := (β f).naturality d
  have hr : F.map ((R i).map a) ≫ r.app (constantRationalComplex U) =
      r.app ((Q U).obj K) ≫ (R (i ≫ f)).map a := r.naturality a
  have hUnit := directImageComp_unit i f K
  change (Q S).map ((pc f).map d ≫ (σ i f).hom.app K) ≫ (β (i ≫ f)).app K ≫ (R (i ≫ f)).map a =
    ((β f).app L ≫ F.map b) ≫ F.map (derivedConstantRestriction i) ≫ r.app (constantRationalComplex U)
  rw [(Q S).map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% hUnit,← hr, reassoc_of% hn]
  change (β f).app L ≫ F.map ((Q X).map d) ≫ F.map ((β i).app K) ≫ F.map ((R i).map a) ≫
    r.app (constantRationalComplex U) = _
  rw [← F.map_comp_assoc,← F.map_comp_assoc,Category.assoc,hd]
  rw [F.map_comp_assoc]

#print axioms sourceRestriction_cochainModel

theorem sourceRestriction_global (hi : Topology.IsOpenEmbedding i) (n : ℤ) :
    (rationalHypercohomology S n).map (sourceRestriction i f) ≫
      (hypercohomology_pushforwardIso (i ≫ f) n (constantRationalComplex U)).hom =
    (hypercohomology_pushforwardIso f n (constantRationalComplex X)).hom ≫ restrictCohomology i hi n := by
  let A := constantRationalComplex U
  let F := DerivedCategory.Plus.homologyFunctor QMod n
  change F.map ((ΓD S).map (sourceRestriction i f)) ≫ F.map ((θ (i ≫ f)).hom.app A) =
    F.map ((θ f).hom.app (constantRationalComplex X)) ≫
      F.map ((ΓD X).map (derivedConstantRestriction i) ≫ (θ i).hom.app A)
  rw [← F.map_comp, ← F.map_comp]
  congr 1
  let x := derivedConstantRestriction i
  let G := ΓD S
  let b := (directImageComp i f).hom.app A
  change G.map ((R f).map x ≫ b) ≫ (θ (i ≫ f)).hom.app A = _
  rw [G.map_comp, Category.assoc, ← derivedSections_comp]
  have hn : G.map ((R f).map x) ≫ (θ f).hom.app ((R i).obj A) =
      (θ f).hom.app (constantRationalComplex X) ≫ (ΓD X).map x := (θ f).hom.naturality x
  exact (reassoc_of% hn) _

#print axioms sourceRestriction_global

private abbrev K₀ := directImageConstant f
private abbrev K₁ := directImageConstant (i ≫ f)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev H (S : TopCat.{0}) := rationalHypercohomology S
private abbrev h (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S)

/-- A first-Leray class whose degree-four coefficient vanishes in a
specified factor of the restriction map restricts to zero on the actual
open total space. The endomorphism can be the doubled odd projection. -/
theorem sourceRestriction_zero_of_firstLeray_factor
    (hi : Topology.IsOpenEmbedding i) (e : K₀ f ⟶ K₀ f)
    {T : RationalSheaves S} (a : (h S 4).obj (K₀ f) ⟶ T)
    (b : T ⟶ (h S 4).obj (K₁ i f))
    (hab : (h S 4).map (e ≫ sourceRestriction i f) = a ≫ b)
    (hAff : IsIso ((firstStepToDegreeOne S 4).app (K₁ i f)))
    (w : (H S 5).obj (((t S).truncLT 5).obj (K₀ f)))
    (hw : sheafCohomologyMap a 1 ((firstStepToDegreeOne S 4).app (K₀ f) w) = 0) :
    restrictCohomology i hi 5 ((hypercohomology_pushforwardIso f 5
      (constantRationalComplex X)).hom ((H S 5).map e (firstStepInclusion (K₀ f) 5 w))) = 0 := by
  let k := e ≫ sourceRestriction i f
  let F := (t S).truncLT 5
  let G := H S 5
  let A₁ := DerivedCategory.Plus.singleFunctor (RationalSheaves S) 0 ⋙ H S 1
  let w' := G.map (F.map k) w
  have hNat := ConcreteCategory.congr_hom (firstStepToDegreeOne_natural 4 k) w
  change (firstStepToDegreeOne S 4).app (K₁ i f) w' =
    sheafCohomologyMap ((h S 4).map k) 1 ((firstStepToDegreeOne S 4).app (K₀ f) w) at hNat
  have hVal : (firstStepToDegreeOne S 4).app (K₁ i f) w' = 0 := by
    rw [hNat,show (h S 4).map k = a ≫ b from hab]
    change A₁.map (a ≫ b) ((firstStepToDegreeOne S 4).app (K₀ f) w) = 0
    rw [A₁.map_comp]
    change (sheafCohomologyMap b 1).hom
      (sheafCohomologyMap a 1 ((firstStepToDegreeOne S 4).app (K₀ f) w)) = 0
    rw [hw,map_zero]
  have hZero : w' = 0 := (ConcreteCategory.bijective_of_isIso
    ((firstStepToDegreeOne S 4).app (K₁ i f))).injective (hVal.trans (map_zero _).symm)
  let J := (t S).truncLTι 5
  have hJ : F.map k ≫ J.app (K₁ i f) = J.app (K₀ f) ≫ k := J.naturality k
  have hn' : G.map (F.map k) ≫ firstStepInclusion (K₁ i f) 5 =
      firstStepInclusion (K₀ f) 5 ≫ G.map k := by
    change G.map (F.map k) ≫ G.map (J.app (K₁ i f)) =
      G.map (J.app (K₀ f)) ≫ G.map k
    rw [← G.map_comp, ← G.map_comp, hJ]
  have hn := ConcreteCategory.congr_hom hn'.symm w
  change G.map k (firstStepInclusion (K₀ f) 5 w) =
    (firstStepInclusion (K₁ i f) 5).hom w' at hn
  have hc := ConcreteCategory.congr_hom (sourceRestriction_global i f hi 5)
    (G.map e (firstStepInclusion (K₀ f) 5 w))
  let c₁ := (hypercohomology_pushforwardIso (i ≫ f) 5 (constantRationalComplex U)).hom
  change c₁ (G.map (sourceRestriction i f) (G.map e (firstStepInclusion (K₀ f) 5 w))) = _ at hc
  have heq : G.map k (firstStepInclusion (K₀ f) 5 w) =
      G.map (sourceRestriction i f) (G.map e (firstStepInclusion (K₀ f) 5 w)) := by
    rw [show k = e ≫ sourceRestriction i f from rfl,G.map_comp]
    rfl
  exact hc.symm.trans ((congrArg c₁ heq.symm).trans (by rw [hn,hZero,map_zero,map_zero]))

#print axioms sourceRestriction_zero_of_firstLeray_factor

/-- The coefficient of the actual restriction followed by the prescribed
endomorphism, factored through its image sheaf. -/
def sourceRestrictionImageQuotient (e : K₀ f ⟶ K₀ f) :
    (h S 4).obj (K₀ f) ⟶ image ((h S 4).map (e ≫ sourceRestriction i f)) :=
  factorThruImage ((h S 4).map (e ≫ sourceRestriction i f))

theorem sourceRestriction_zero_of_firstLeray_image
    (hi : Topology.IsOpenEmbedding i) (e : K₀ f ⟶ K₀ f)
    (hAff : IsIso ((firstStepToDegreeOne S 4).app (K₁ i f)))
    (w : (H S 5).obj (((t S).truncLT 5).obj (K₀ f)))
    (hw : sheafCohomologyMap (sourceRestrictionImageQuotient i f e) 1
        ((firstStepToDegreeOne S 4).app (K₀ f) w) = 0) :
    restrictCohomology i hi 5 ((hypercohomology_pushforwardIso f 5
      (constantRationalComplex X)).hom ((H S 5).map e (firstStepInclusion (K₀ f) 5 w))) = 0 :=
  sourceRestriction_zero_of_firstLeray_factor i f hi e (sourceRestrictionImageQuotient i f e)
    (image.ι _) (image.fac _).symm hAff w hw

section Sign

variable (s : X ⟶ X) (hs : s ≫ f = f)

/-- The native derived morphism induced by a sign map over the base. -/
def sourceOverEndomorphism : K₀ f ⟶ K₀ f :=
  sourceRestriction s f ≫ eqToHom (congrArg directImageConstant hs)

private theorem compIso_eq_after_transport {u v : X ⟶ S} (h : u = v) (n : ℤ) :
    (H S n).map (eqToHom (congrArg directImageConstant h)) ≫
        (hypercohomology_pushforwardIso v n (constantRationalComplex X)).hom =
      (hypercohomology_pushforwardIso u n (constantRationalComplex X)).hom := by
  subst v
  let c : (H S n).obj (directImageConstant u) ⟶ _ :=
    (hypercohomology_pushforwardIso u n (constantRationalComplex X)).hom
  change (H S n).map (𝟙 (directImageConstant u)) ≫ c = c
  exact (congrArg (fun k => k ≫ c) ((H S n).map_id _)).trans (Category.id_comp _)

theorem sourceOverEndomorphism_global (hs' : Topology.IsOpenEmbedding s) (n : ℤ) :
    (H S n).map (sourceOverEndomorphism f s hs) ≫
        (hypercohomology_pushforwardIso f n (constantRationalComplex X)).hom =
      (hypercohomology_pushforwardIso f n (constantRationalComplex X)).hom ≫
        restrictCohomology s hs' n := by
  rw [sourceOverEndomorphism,(H S n).map_comp,Category.assoc,compIso_eq_after_transport hs n]
  exact sourceRestriction_global s f hs' n

local instance (n : ℤ) : (H S n).Additive := by
  unfold H rationalHypercohomology derivedRationalGlobalSections
  infer_instance

/-- Subtracting the actual sign on the derived complex is the same as
subtracting the induced sign on ordinary cohomology. -/
theorem sourceOverEndomorphism_difference (hs' : Topology.IsOpenEmbedding s)
    (z : (H S 5).obj (K₀ f)) :
    let c : (H S 5).obj (K₀ f) ⟶ rationalSheafCohomology X 5 (constantRationalSheaf X) :=
      (hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom
    c ((H S 5).map (𝟙 _ - sourceOverEndomorphism f s hs) z) =
        c z - restrictCohomology s hs' 5 (c z) := by
  let F := H S 5
  let c : F.obj (K₀ f) ⟶ rationalSheafCohomology X 5 (constantRationalSheaf X) :=
    (hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom
  let q := sourceOverEndomorphism f s hs
  have hnat := ConcreteCategory.congr_hom (sourceOverEndomorphism_global f s hs hs' 5) z
  change c (F.map q z) = restrictCohomology s hs' 5 (c z) at hnat
  change c (F.map (𝟙 _ - q) z) = c z - restrictCohomology s hs' 5 (c z)
  have hSub : F.map (𝟙 _ - q) = F.map (𝟙 _) - F.map q := F.map_sub
  have hmap : F.map (𝟙 _ - q) = 𝟙 _ - F.map q :=
    hSub.trans (congrArg (fun k => k - F.map q) (F.map_id _))
  rw [hmap]
  change c.hom (z - F.map q z) = c z - restrictCohomology s hs' 5 (c z)
  rw [map_sub,hnat]

/-- Subtracting the actual sign gives twice the class on the odd part. -/
theorem sourceOverEndomorphism_doubledOdd (hs' : Topology.IsOpenEmbedding s)
    (z : (H S 5).obj (K₀ f))
    (hz : restrictCohomology s hs' 5
      ((hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom z) =
        -((hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom z)) :
    (hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom
      ((H S 5).map (𝟙 _ - sourceOverEndomorphism f s hs) z) =
        2 • ((hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom z) := by
  let c : (H S 5).obj (K₀ f) ⟶ rationalSheafCohomology X 5 (constantRationalSheaf X) :=
    (hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom
  change c ((H S 5).map (𝟙 _ - sourceOverEndomorphism f s hs) z) = 2 • c z
  change restrictCohomology s hs' 5 (c z) = -(c z) at hz
  exact (sourceOverEndomorphism_difference f s hs hs' z).trans (by rw [hz,sub_neg_eq_add,two_nsmul])

end Sign

#print axioms sourceRestriction_zero_of_firstLeray_image
#print axioms sourceOverEndomorphism_difference
#print axioms sourceOverEndomorphism_doubledOdd

end
end MumfordUpstream.CurveMarkedOpenLeray
