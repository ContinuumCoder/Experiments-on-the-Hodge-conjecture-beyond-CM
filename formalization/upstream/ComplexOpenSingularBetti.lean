import MumfordUpstream.ComplexOpenResolutionComparison
import MumfordUpstream.CochainExtensionComposition

/-! The open part of the complex localization comparison is normalized
by the same singular cochains as the absolute comparison on that open. -/

namespace MumfordUpstream.ComplexOpenSingularBetti

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex Opposite
open MumfordUpstream.ComplexSingularAugmentationOpen MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.SingularSheafPullback
open MumfordUpstream.CochainExtensionComposition MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf
open OAI.Algebra.Homology.MapExtend
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev z := ComplexShape.up ℕ
private abbrev e := ComplexShape.embeddingUpNat
private abbrev k := complexSingularAbsoluteNatComplex
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
private abbrev E (X : TopCat.{0}) (U : Opens X) := supportEvaluation X U

local instance complexSingularOpenPAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance complexSingularOpenEAdd (X : TopCat.{0}) (U : Opens X) : (E X U).Additive := ⟨by intros; rfl⟩

private abbrev U₀ {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U
private abbrev R (X : TopCat.{0}) (U : Opens X) := openRestrictionPushforward X U
local instance complexSingularOpenRAdd (X : TopCat.{0}) (U : Opens X) : (R X U).Additive := ⟨by intros; rfl⟩

private abbrev j (X : TopCat.{0}) := complexConstantInjectiveComplex X

private abbrev pushedExtensionIso {X Y : TopCat.{0}} (f : X ⟶ Y) (K : CochainComplex (A X) ℕ) :=
  mapExtendCanonicalIso (P f) K e

private abbrev FC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev fC := FC.mapHomologicalComplex z
private abbrev obs (X : TopCat.{0}) (U : Opens X) := Basic.singularCochains C (U₀ U)
private abbrev raw (X : TopCat.{0}) (U : Opens X) :=
  fC.map (OpenSheafComparison.singularCochainsToOpenSheafSections C X U)

def singularRestriction {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (complexSingularAbsoluteComplex Y).obj ⟶
      ((P f).mapHomologicalComplex (.up ℤ)).obj (complexSingularAbsoluteComplex X).obj :=
  extendMap (complexSingularPullbackNat f) e ≫ (pushedExtensionIso f (k X)).inv

/-- The additive map from actual open singular cochains into the
sections of the nonnegative singular sheaf complex. -/
def complexOpenCochainReadout (X : TopCat.{0}) (U : Opens X) :
    (fC.obj (obs X U)).extend e ⟶
      ((E X U).mapHomologicalComplex (.up ℤ)).obj (complexSingularAbsoluteComplex X).obj :=
  extendMap (raw X U) e ≫ (mapExtendCanonicalIso (E X U) (k X) e).inv

set_option maxHeartbeats 3800000 in
/-- The raw open-cochain comparison is compatible with geometric
pullback, including extension to the integer-indexed complex. -/
theorem complexOpenCochainReadout_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (U : Opens Y) :
    let W := (Opens.map f).obj U
    complexOpenCochainReadout Y U ≫ ((E Y U).mapHomologicalComplex (.up ℤ)).map (singularRestriction f) =
      extendMap (fC.map (Functor.singularPullback C (inverseImageOpenMap f U))) e ≫
        complexOpenCochainReadout X W := by
  intro W
  let G := E Y U
  let H := E X W
  let YZ := G.mapHomologicalComplex (.up ℤ)
  let YN := G.mapHomologicalComplex z
  let p := pushedExtensionIso f (k X)
  let q := mapExtendCanonicalIso G (k Y) e
  let r := mapExtendCanonicalIso G (((P f).mapHomologicalComplex z).obj (k X)) e
  let t := mapExtendCanonicalIso H (k X) e
  let a := complexSingularPullbackNat f
  let d := fC.map (Functor.singularPullback C (inverseImageOpenMap f U))
  have hComp : t.hom = YZ.map p.hom ≫ r.hom := mapExtendCanonicalIso_comp (P f) G (k X)
  have hNat : YZ.map (extendMap a e) ≫ r.hom = q.hom ≫ extendMap (YN.map a) e :=
    mapExtendCanonicalIso_naturality G (k Y) e a
  have hRead : YZ.map (singularRestriction f) ≫ t.hom = q.hom ≫ extendMap (YN.map a) e := by
    change YZ.map (extendMap a e ≫ p.inv) ≫ t.hom = _
    rw [hComp,YZ.map_comp,Category.assoc,Iso.map_inv_hom_id_assoc,hNat]
  have hRaw : raw Y U ≫ YN.map a = d ≫ raw X W := by
    have h := singularSheafSectionsPullback_unit C f U
    have h' := congrArg fC.map h
    rw [fC.map_comp,fC.map_comp] at h'
    exact h'
  apply (cancel_mono t.hom).mp
  change (extendMap (raw Y U) e ≫ q.inv) ≫ YZ.map (singularRestriction f) ≫ t.hom =
    (extendMap d e ≫ extendMap (raw X W) e ≫ t.inv) ≫ t.hom
  simp only [Category.assoc,hRead,q.inv_hom_id_assoc,t.inv_hom_id]
  have h := congrArg (fun u => extendMap u e) hRaw
  have ht : extendMap d e ≫ extendMap (raw X W) e ≫ 𝟙 _ =
      extendMap (d ≫ raw X W) e :=
    (congrArg (extendMap d e ≫ ·) (Category.comp_id (extendMap (raw X W) e))).trans
      (extendMap_comp d (raw X W) e).symm
  exact (extendMap_comp (raw Y U) (YN.map a) e).symm.trans (h.trans ht.symm)

#print axioms complexOpenCochainReadout_pullback

private def openSectionRestriction {X : TopCat.{0}} {U V : Opens X} (j : U ⟶ V) :
    E X V ⟶ E X U :=
  Functor.whiskerLeft (sheafToPresheaf (Opens.grothendieckTopology X) Ab)
    ((evaluation (Opens X)ᵒᵖ Ab).map j.op)

private theorem complexOpenCochainReadout_restrict (X : TopCat.{0}) {U V : Opens X} (j : U ⟶ V) :
    complexOpenCochainReadout X V ≫
      ((openSectionRestriction j).mapHomologicalComplex (.up ℤ)).app (complexSingularAbsoluteComplex X).obj =
    extendMap (fC.map (Functor.singularPullback C ((Opens.toTopCat X).map j))) e ≫
      complexOpenCochainReadout X U := by
  let K := k X
  let a := openSectionRestriction j
  let p := mapExtendCanonicalIso (E X V) K e
  let q := mapExtendCanonicalIso (E X U) K e
  let r := (a.mapHomologicalComplex (.up ℕ)).app K
  let b := (a.mapHomologicalComplex (.up ℤ)).app (K.extend e)
  let m := fC.map (Functor.singularPullback C ((Opens.toTopCat X).map j))
  have h₁ : b ≫ q.hom = p.hom ≫ extendMap r e :=
    mapExtendCanonicalIso_natTrans (E X V) K e a
  have h₂ : raw X V ≫ r = m ≫ raw X U := by
    have h := congrArg fC.map (OpenSheafComparison.singularCochainsToOpenSheafSections_naturality C X j)
    rw [fC.map_comp,fC.map_comp] at h
    exact h.symm
  apply (cancel_mono q.hom).mp
  change (extendMap (raw X V) e ≫ p.inv) ≫ b ≫ q.hom =
    (extendMap m e ≫ extendMap (raw X U) e ≫ q.inv) ≫ q.hom
  simp only [Category.assoc,h₁,p.inv_hom_id_assoc,q.inv_hom_id]
  have h := congrArg (fun u => extendMap u e) h₂
  have ht : extendMap m e ≫ extendMap (raw X U) e ≫ 𝟙 _ =
      extendMap (m ≫ raw X U) e :=
    (congrArg (extendMap m e ≫ ·) (Category.comp_id (extendMap (raw X U) e))).trans
      (extendMap_comp m (raw X U) e).symm
  exact (extendMap_comp (raw X V) r e).symm.trans (h.trans ht.symm)

private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance complexOpenΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩

private theorem openPreimageSelf {X : TopCat.{0}} (U : Opens X) :
    (Opens.map U.inclusion').obj U = (⊤ : Opens (U₀ U)) := by
  ext x
  change (x.val ∈ U) ↔ x ∈ (⊤ : Opens (U₀ U))
  simp [x.property]

private theorem globalToOpenSections_directImage_isIso {X : TopCat.{0}} (U : Opens X) (L : A (U₀ U)) :
    IsIso ((globalToOpenSections X U).app ((P U.inclusion').obj L)) := by
  let d := (Opens.map U.inclusion').op.map ((homOfLE (le_top : U ≤ ⊤)).op)
  change IsIso (L.presheaf.map d)
  have hd : (Opens.map U.inclusion').obj (⊤ : Opens X) = (Opens.map U.inclusion').obj U := by
    rw [openPreimageSelf]
    ext x
    simp
  have h : d = eqToHom (congrArg op hd) := Subsingleton.elim _ _
  rw [h]
  infer_instance

private def globalToOpenSectionsDirectImage : ∀ {X : TopCat.{0}} (U : Opens X)
    (L : CochainComplex (A (U₀ U)) ℤ),
    ((Γ X).mapHomologicalComplex (.up ℤ)).obj (((P U.inclusion').mapHomologicalComplex (.up ℤ)).obj L) ≅
    ((E X U).mapHomologicalComplex (.up ℤ)).obj (((P U.inclusion').mapHomologicalComplex (.up ℤ)).obj L) := by
  intro X U L
  let P₀ := (P U.inclusion').mapHomologicalComplex (.up ℤ)
  let ρ := (globalToOpenSections X U).mapHomologicalComplex (.up ℤ)
  let d := ρ.app (P₀.obj L)
  let h := globalToOpenSections_directImage_isIso U
  exact HomologicalComplex.Hom.isoOfComponents
    (fun n => @asIso _ _ _ _ (d.f n) (h (L.X n)))
    (fun i j _ => d.comm i j)

/-- After evaluating the complement, the raw class from the ambient
injective resolution is the class read by the intrinsic resolution
on that open. -/
theorem ambientToIndependentOpen_readout (X : TopCat.{0}) [MetrizableSpace X]
    [StronglyLocallyContractibleSpace X] (U : Opens X) [StronglyLocallyContractibleSpace (U₀ U)] (n : ℤ) :
    let F := (E X U).mapHomologicalComplex (.up ℤ)
    let G := (Γ X).mapHomologicalComplex (.up ℤ)
    let R₀ := (R X U).mapHomologicalComplex (.up ℤ)
    let A₀ := (NatIso.mapHomologicalComplex (openRestrictedGlobalSectionsIso X U) (.up ℤ)).app
      (complexSingularAbsoluteComplex X).obj
    let L := globalToOpenSectionsDirectImage U (j (U₀ U))
    homologyMap A₀.inv n ≫ homologyMap (G.map (R₀.map (complexSingularToInjective X))) n ≫
      homologyMap (G.map (ambientRestrictionDirectImageComparison X U)) n =
    homologyMap (F.map (singularToIndependentOpen X U)) n ≫ homologyMap L.inv n := by
  intro F G R₀ A₀ L
  let K := (complexSingularAbsoluteComplex X).obj
  let a := G.map (R₀.map (complexSingularToInjective X))
  let b := G.map (ambientRestrictionDirectImageComparison X U)
  let c := F.map (complexSingularToInjective X ≫ complexAmbientInjectiveRestriction X U ≫ ambientRestrictionDirectImageComparison X U)
  let d := F.map (singularToIndependentOpen X U)
  have hr : a ≫ b ≫ L.hom = A₀.hom ≫ c :=
    openRestrictedSectionMap_readout U (complexSingularToInjective X) (ambientRestrictionDirectImageComparison X U)
  let H₀ := homologyFunctor Ab (.up ℤ) n
  let u := H₀.mapIso A₀
  let v := H₀.mapIso L
  have hc : H₀.map c = H₀.map d := independentOpenComparison_onSections X U n
  have h : H₀.map a ≫ H₀.map b ≫ v.hom = u.hom ≫ H₀.map c := by
    have h₀ := congrArg H₀.map hr
    rw [H₀.map_comp,H₀.map_comp,H₀.map_comp] at h₀
    exact h₀
  apply (cancel_mono v.hom).mp
  change (u.inv ≫ H₀.map a ≫ H₀.map b) ≫ v.hom = (H₀.map d ≫ v.inv) ≫ v.hom
  simp only [Category.assoc,h,u.inv_hom_id_assoc,v.inv_hom_id,hc]
  exact (Category.comp_id (H₀.map d)).symm

#print axioms ambientToIndependentOpen_readout

/-- The complement input to localization is computed by the ordinary
singular cochains of the intrinsic open space. -/
theorem ambientOpenCochainComparison_readout (X : TopCat.{0}) [MetrizableSpace X]
    [StronglyLocallyContractibleSpace X] (U : Opens X) [StronglyLocallyContractibleSpace (U₀ U)]
    (n : ℤ) :
    let Y := U₀ U
    let f := U.inclusion'
    let W := (Opens.map f).obj U
    let G := (Γ X).mapHomologicalComplex (.up ℤ)
    let R₀ := (R X U).mapHomologicalComplex (.up ℤ)
    let A₀ := (NatIso.mapHomologicalComplex (openRestrictedGlobalSectionsIso X U) (.up ℤ)).app
      (complexSingularAbsoluteComplex X).obj
    let L := globalToOpenSectionsDirectImage U (j Y)
    homologyMap (complexOpenCochainReadout X U) n ≫ homologyMap A₀.inv n ≫
      homologyMap (G.map (R₀.map (complexSingularToInjective X))) n ≫
      homologyMap (G.map (ambientRestrictionDirectImageComparison X U)) n ≫ homologyMap L.hom n =
    homologyMap (extendMap (fC.map (Functor.singularPullback C (inverseImageOpenMap f U))) e) n ≫
      homologyMap (complexOpenCochainReadout Y W) n ≫
      homologyMap (((E Y W).mapHomologicalComplex (.up ℤ)).map (complexSingularToInjective Y)) n := by
  intro Y f W G R₀ A₀ L
  let F := (E X U).mapHomologicalComplex (.up ℤ)
  let H₀ := homologyFunctor Ab (.up ℤ) n
  let a := complexOpenCochainReadout X U
  let a' := complexOpenCochainReadout Y W
  let t := complexSingularToInjective Y
  let d := extendMap (fC.map (Functor.singularPullback C (inverseImageOpenMap f U))) e
  have h₁ := ambientToIndependentOpen_readout X U n
  have h₂ : a ≫ F.map (singularRestriction f) = d ≫ a' :=
    complexOpenCochainReadout_pullback f U
  have h₃ : a ≫ F.map (singularToIndependentOpen X U) =
    d ≫ a' ≫ ((E Y W).mapHomologicalComplex (.up ℤ)).map t := by
    change a ≫ F.map (singularRestriction f ≫ ((P f).mapHomologicalComplex (.up ℤ)).map t) = _
    rw [F.map_comp,← Category.assoc,h₂,Category.assoc]
    rfl
  have h₄ := congrArg H₀.map h₃
  simp only [H₀.map_comp] at h₄
  change H₀.map a ≫ H₀.map (singularToIndependentOpen X U |> F.map) =
    H₀.map d ≫ H₀.map a' ≫ H₀.map (((E Y W).mapHomologicalComplex (.up ℤ)).map t) at h₄
  rw [reassoc_of% h₁]
  let v := H₀.mapIso L
  let k := H₀.map (F.map (singularToIndependentOpen X U))
  change H₀.map a ≫ k ≫ v.inv ≫ v.hom = _
  rw [v.inv_hom_id,Category.comp_id]
  exact h₄

#print axioms ambientOpenCochainComparison_readout

private theorem directImageOpenSectionRes {X : TopCat.{0}} (U : Opens X)
    (K : CochainComplex (A (U₀ U)) ℤ) :
    let Y := U₀ U
    let W := (Opens.map U.inclusion').obj U
    let j₀ : W ⟶ (⊤ : Opens Y) := homOfLE le_top
    (globalToOpenSectionsDirectImage U K).hom = ((openSectionRestriction j₀).mapHomologicalComplex (.up ℤ)).app K := by
  intro Y W j₀
  apply HomologicalComplex.Hom.ext
  funext n
  let a := (Opens.map U.inclusion').op.map ((homOfLE (le_top : U ≤ ⊤)).op)
  have h : a = j₀.op := Subsingleton.elim _ _
  change (K.X n).presheaf.map a = (K.X n).presheaf.map j₀.op
  exact congrArg (K.X n).presheaf.map h

/-- The singular input to the derived localization boundary is the
ordinary absolute class of the open, in the usual top-open convention. -/
theorem ambientOpenCochainComparison_top (X : TopCat.{0}) [MetrizableSpace X]
    [StronglyLocallyContractibleSpace X] (U : Opens X) [StronglyLocallyContractibleSpace (U₀ U)]
    (n : ℤ) :
    let Y := U₀ U
    let G := (Γ X).mapHomologicalComplex (.up ℤ)
    let R₀ := (R X U).mapHomologicalComplex (.up ℤ)
    let A₀ := (NatIso.mapHomologicalComplex (openRestrictedGlobalSectionsIso X U) (.up ℤ)).app
      (complexSingularAbsoluteComplex X).obj
    homologyMap (complexOpenCochainReadout X U) n ≫ homologyMap A₀.inv n ≫
      homologyMap (G.map (R₀.map (complexSingularToInjective X))) n ≫
      homologyMap (G.map (ambientRestrictionDirectImageComparison X U)) n =
    homologyMap (extendMap (fC.map (Functor.singularPullback C (Opens.inclusionTopIso Y).hom)) e) n ≫
      homologyMap (complexOpenCochainReadout Y ⊤) n ≫
      homologyMap (((Γ Y).mapHomologicalComplex (.up ℤ)).map (complexSingularToInjective Y)) n := by
  intro Y G R₀ A₀
  let f := U.inclusion'
  let W := (Opens.map f).obj U
  let x : W ⟶ (⊤ : Opens Y) := homOfLE le_top
  let c := (Opens.toTopCat Y).map x
  let h := (Opens.inclusionTopIso Y).hom
  let S := (Γ Y).mapHomologicalComplex (.up ℤ)
  let V := (E Y W).mapHomologicalComplex (.up ℤ)
  let a := (complexSingularAbsoluteComplex Y).obj
  let q := complexSingularToInjective Y
  let r := (openSectionRestriction x).mapHomologicalComplex (.up ℤ)
  let L := globalToOpenSectionsDirectImage U (j Y)
  let B := homologyFunctor Ab (.up ℤ) n
  let p := complexOpenCochainReadout Y ⊤
  let p' := complexOpenCochainReadout Y W
  let d := fun {Y₁ Y₂ : TopCat.{0}} (x : Y₁ ⟶ Y₂) => extendMap (fC.map (Functor.singularPullback C x)) e
  have hl : L.hom = r.app (j Y) := directImageOpenSectionRes U (j Y)
  have h₂ : S.map q ≫ L.hom = r.app a ≫ V.map q := by
    rw [hl]
    exact r.naturality q
  have h₃ : p ≫ r.app a = d c ≫ p' := complexOpenCochainReadout_restrict Y x
  have hf : inverseImageOpenMap f U = c ≫ h := by
    apply TopCat.ext
    intro t
    rfl
  have hd : d (inverseImageOpenMap f U) = d h ≫ d c := by
    change extendMap (fC.map (Functor.singularPullback C (inverseImageOpenMap f U))) e = _
    rw [hf,Functor.singularPullback_comp,fC.map_comp,extendMap_comp]
  have he : d h ≫ p ≫ S.map q ≫ L.hom = d (inverseImageOpenMap f U) ≫ p' ≫ V.map q := by
    rw [h₂,reassoc_of% h₃,hd,Category.assoc]
  have hh := congrArg B.map he
  simp only [B.map_comp] at hh
  apply (cancel_mono (B.mapIso L).hom).mp
  simp only [Category.assoc]
  exact (ambientOpenCochainComparison_readout X U n).trans hh.symm

#print axioms ambientOpenCochainComparison_top

end
end MumfordUpstream.ComplexOpenSingularBetti
