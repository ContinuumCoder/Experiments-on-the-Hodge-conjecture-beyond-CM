import MumfordUpstream.RationalOpenBaseChangeMate
import MumfordUpstream.RationalFlasqueGlobalSections
import Mumford.CurveDerivedStalk
import MumfordUpstream.CurveFiberStalk

/-! The ordinary singular Betti restriction is the derived restriction
used by the rational Leray support argument. -/

namespace MumfordUpstream.RationalBettiOpenRestriction

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveDerivedStalk
open Mumford.RationalOpenCochainComparison
open MumfordUpstream.RationalOpenBaseChangeMate MumfordUpstream.RationalFlasqueGlobalSections
open MumfordUpstream.RationalDirectImageOpenBaseChange
open Mumford.CurveFiberStalk
open MumfordUpstream.CurveBettiGlobalComparison MumfordUpstream.RationalResolutionDerivedGlobal
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev e := ComplexShape.embeddingUpNat
private abbrev Γ := rationalGlobalSections
private abbrev ΓD := derivedRationalGlobalSections

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) R).isRightAdjoint
local instance (X : TopCat.{0}) : (Γ X).Additive := Functor.additive_of_preserves_binary_products _
local instance {X : TopCat.{0}} (W : Opens X) : (openRestriction W).Additive where
  map_add := rfl

private abbrev Qm := DerivedCategory.Plus.Q (C := R)
private abbrev H (n : ℕ) := DerivedCategory.Plus.homologyFunctor R (n : ℤ)
private abbrev opTop {X : TopCat.{0}} (W : Opens X) := (Opens.toTopCat X).obj W
private abbrev plus {A : Type*} [Category A] [HasZeroObject A] [Preadditive A] (K : CochainComplex A ℕ) :
    CochainComplex.Plus A := ⟨K.extend e, ⟨0,inferInstance⟩⟩
private abbrev K {X : TopCat.{0}} (W : Opens X) := Basic.singularCochains Q (opTop W)

variable {X : TopCat.{0}} [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (I : InjectiveResolution (constantRationalSheaf X))

private abbrev M := ofInjectiveResolution X I
private abbrev L := (InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus.obj (M I).terms
private abbrev LW (W : Opens X) := (openRestriction W).mapCochainComplexPlus.obj (L I)
private abbrev a := (M I).resolve
private abbrev CW (W : Opens X) := (rationalSheafSections W).mapCochainComplexPlus.obj (L I)
private abbrev G {X : TopCat.{0}} (W : Opens X) := rationalSheafSections W

private def c (W : Opens X) : plus (K W) ⟶ CW I W :=
  ⟨extendMap (openToInjective I W) e ≫ (mapExtendCanonicalIso (G W) I.cocomplex e).inv⟩

private theorem c_isQuasiIso (W : Opens X) : QuasiIso (c I W).hom := by
  let : QuasiIso (openToInjective I W) := openToInjective_quasiIso I W
  exact quasiIso_comp _ _

private abbrev incl (W : Opens X) := (Opens.toTopCat X).map (homOfLE (le_top : W ≤ ⊤))
private def p (W : Opens X) : plus (K (⊤ : Opens X)) ⟶ plus (K W) :=
  ⟨extendMap (Functor.singularPullback Q (incl W)) e⟩

omit [MetrizableSpace X] in
private theorem c_naturality (W : Opens X) :
    p W ≫ c I W = c I ⊤ ≫ topSectionCochainRestriction W (L I) := by
  let r := homOfLE (le_top : W ≤ ⊤)
  let t : G (⊤ : Opens X) ⟶ G W :=
    Functor.whiskerLeft (TopCat.Sheaf.forget R X) ((evaluation (Opens X)ᵒᵖ R).map r.op)
  let E₁ := mapExtendCanonicalIso (G (⊤ : Opens X)) I.cocomplex e
  let E₂ := mapExtendCanonicalIso (G W) I.cocomplex e
  have ht : (topSectionCochainRestriction W (L I)).hom =
      (t.mapHomologicalComplex (.up ℤ)).app (I.cocomplex.extend e) := by
    ext n
    rfl
  have hE : (topSectionCochainRestriction W (L I)).hom ≫ E₂.hom =
      E₁.hom ≫ extendMap ((t.mapHomologicalComplex (.up ℕ)).app I.cocomplex) e := by
    rw [ht]
    exact mapExtendCanonicalIso_natTrans (G (⊤ : Opens X)) I.cocomplex e t
  apply (CochainComplex.Plus.ι R).map_injective
  change extendMap (Functor.singularPullback Q (incl W)) e ≫
    (extendMap (openToInjective I W) e ≫ E₂.inv) =
    (extendMap (openToInjective I ⊤) e ≫ E₁.inv) ≫ (topSectionCochainRestriction W (L I)).hom
  apply (cancel_mono E₂.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hE, E₁.inv_hom_id_assoc, ← extendMap_comp, ← extendMap_comp]
  exact congrArg (extendMap · e) (openToInjective_naturality I r)

omit [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X] in
private theorem globalUnitIsoRestrict (W : Opens X) : IsIso ((Γ (opTop W)).rightDerivedFunctorPlusUnit.app (LW I W)) := by
  have hL (n : ℤ) : Injective ((L I).obj.X n) := ((M I).terms.obj.X n).property
  have hF (n : ℤ) : ((LW I W).obj.X n).IsFlasque := by
    let : Injective ((L I).obj.X n) := hL n
    let : ((L I).obj.X n).IsFlasque := injective_isFlasque _
    constructor
    intro U V f
    change Epi (((L I).obj.X n).obj.map _)
    infer_instance
  let s := Classical.choose (LW I W).property
  let : (LW I W).obj.IsStrictlyGE s := Classical.choose_spec (LW I W).property
  exact globalSectionsUnit_isIso_of_flasque (LW I W) s hF

private def δ (W : Opens X) : Qm.obj (plus (K W)) ⟶ rationalSections (opTop W) :=
  Qm.map (c I W ≫ (openGlobalSectionCochainIso W (L I)).inv) ≫
    (Γ (opTop W)).rightDerivedFunctorPlusUnit.app (LW I W) ≫
    (ΓD (opTop W)).map (restrictedOpenResolutionIso W (a I)).hom

private def δ₀ : Qm.obj (plus (K (⊤ : Opens X))) ⟶ rationalSections X :=
  Qm.map (c I ⊤ ≫ (topGlobalSectionCochainIso (L I)).inv) ≫
    (Γ X).rightDerivedFunctorPlusUnit.app (L I) ≫ (ΓD X).map (a I).hom

private theorem δ_natural (W : Opens X) : δ₀ I ≫ rationalSectionsRestriction W.inclusion' W.isOpenEmbedding =
    Qm.map (p W) ≫ δ I W := by
  let L₀ := L I
  let t := (topGlobalSectionCochainIso L₀)
  let u := (openGlobalSectionCochainIso W L₀)
  let j := openGlobalSectionCochainRestriction W L₀
  have h := rationalSectionsRestriction_cochainModel W (a I)
  have h₀ : t.inv ≫ j = topSectionCochainRestriction W L₀ ≫ u.inv := by
    rw [← cancel_mono u.hom, Category.assoc, openGlobalSectionCochainRestriction_normalized,
      Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (Qm.map (c I ⊤ ≫ t.inv) ≫ (Γ X).rightDerivedFunctorPlusUnit.app L₀ ≫ (ΓD X).map (a I).hom) ≫ _ =
    Qm.map (p W) ≫ Qm.map (c I W ≫ u.inv) ≫ _
  simp only [Category.assoc]
  rw [h, ← Qm.map_comp_assoc, ← Qm.map_comp_assoc, Category.assoc (c I ⊤), h₀]
  have hComp : c I ⊤ ≫ topSectionCochainRestriction W L₀ ≫ u.inv =
      p W ≫ c I W ≫ u.inv := by
    rw [← Category.assoc, ← c_naturality I W, Category.assoc]
  exact congrArg (fun x => Qm.map x ≫ (Γ (opTop W)).rightDerivedFunctorPlusUnit.app (LW I W) ≫
    (ΓD (opTop W)).map (restrictedOpenResolutionIso W (a I)).hom) hComp

private theorem δ_isIso (W : Opens X) : IsIso (δ I W) := by
  let : IsIso (Qm.map (c I W)) := Localization.inverts Qm (CochainComplex.Plus.quasiIso _) _ (c_isQuasiIso I W)
  let : IsIso ((Γ (opTop W)).rightDerivedFunctorPlusUnit.app (LW I W)) := globalUnitIsoRestrict I W
  unfold δ
  rw [Qm.map_comp]
  infer_instance

private theorem δ₀_isIso : IsIso (δ₀ I) := by
  let : IsIso (Qm.map (c I ⊤)) := Localization.inverts Qm (CochainComplex.Plus.quasiIso _) _ (c_isQuasiIso I ⊤)
  let : ∀ n, Injective ((L I).obj.X n) := fun n => ((M I).terms.obj.X n).property
  unfold δ₀
  rw [Qm.map_comp]
  infer_instance

private def ι (W : Opens X) (n : ℕ) : (K W).homology n ≅ (H n).obj (Qm.obj (plus (K W))) :=
  ((K W).extendHomologyIso e (rfl : e.f n = (n : ℤ))).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors R (n : ℤ)).app ((K W).extend e)).symm

/-- The ordinary Betti model, using the same ambient injective resolution
for all restrictions. -/
def openBettiSheafIso (W : Opens X) (n : ℕ) :
    Basic.singularCohomology Q (opTop W) n ≅ rationalSheafCohomology (opTop W) (n : ℤ) (constantRationalSheaf (opTop W)) :=
  ι W n ≪≫ (H n).mapIso (@asIso _ _ _ _ (δ I W) (δ_isIso I W))

/-- The corresponding comparison on the whole compact space. -/
def globalBettiSheafIso (n : ℕ) : Basic.singularCohomology Q (opTop (⊤ : Opens X)) n ≅
    rationalSheafCohomology X (n : ℤ) (constantRationalSheaf X) :=
  ι ⊤ n ≪≫ (H n).mapIso (@asIso _ _ _ _ (δ₀ I) (δ₀_isIso I))

/-- The restriction used in the Leray correction is exactly the
topological restriction on ordinary singular cohomology. -/
theorem bettiSheafIso_restrict (W : Opens X) (n : ℕ) :
    (globalBettiSheafIso I n).hom ≫ restrictCohomology W.inclusion' W.isOpenEmbedding (n : ℤ) =
      Functor.singularCohomologyPullback Q (incl W) n ≫ (openBettiSheafIso I W n).hom := by
  let A := (DerivedCategory.homologyFunctorFactors R (n : ℤ)).app ((K (⊤ : Opens X)).extend e)
  let B := (DerivedCategory.homologyFunctorFactors R (n : ℤ)).app ((K W).extend e)
  let E₀ := (K (⊤ : Opens X)).extendHomologyIso e (rfl : e.f n = (n : ℤ))
  let E₁ := (K W).extendHomologyIso e (rfl : e.f n = (n : ℤ))
  let u := Functor.singularPullback Q (incl W)
  have hn : (H n).map (Qm.map (p W)) ≫ B.hom = A.hom ≫ homologyMap (extendMap u e) (n : ℤ) :=
    (DerivedCategory.homologyFunctorFactors R (n : ℤ)).hom.naturality (extendMap u e)
  have hE : homologyMap (extendMap u e) (n : ℤ) ≫ E₁.hom = E₀.hom ≫ homologyMap u n :=
    extendHomologyIso_hom_naturality u e (rfl : e.f n = (n : ℤ))
  have hnorm : (ι (⊤ : Opens X) n).hom ≫ (H n).map (Qm.map (p W)) = homologyMap u n ≫ (ι W n).hom := by
    apply (cancel_mono (B.hom ≫ E₁.hom)).mp
    change (E₀.inv ≫ A.inv) ≫ (H n).map (Qm.map (p W)) ≫ (B.hom ≫ E₁.hom) =
      (homologyMap u n ≫ E₁.inv ≫ B.inv) ≫ B.hom ≫ E₁.hom
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% hn, A.inv_hom_id_assoc, hE, E₀.inv_hom_id_assoc]
  change ((ι (⊤ : Opens X) n).hom ≫ (H n).map (δ₀ I)) ≫
      (H n).map (rationalSectionsRestriction W.inclusion' W.isOpenEmbedding) =
    homologyMap u n ≫ (ι W n).hom ≫ (H n).map (δ I W)
  rw [Category.assoc, ← (H n).map_comp, δ_natural I W, (H n).map_comp, ← Category.assoc, hnorm, Category.assoc]

#print axioms bettiSheafIso_restrict

private abbrev middleOpen (W : Opens X) (V : Opens (opTop W)) :=
  W.isOpenEmbedding.functor.obj V

private abbrev middleInclusion (W : Opens X) (V : Opens (opTop W)) :
    middleOpen W V ⟶ W := homOfLE (by
  rintro x ⟨y,hy,rfl⟩
  exact y.property)

private def middleSectionRestriction (W : Opens X) (V : Opens (opTop W)) :
    CW I W ⟶ CW I (middleOpen W V) := by
  refine ⟨⟨fun n => ((L I).obj.X n).obj.map (middleInclusion W V).op, ?_⟩⟩
  intro n m _
  exact ((L I).obj.d n m).hom.naturality (middleInclusion W V).op

private abbrev nestedModel (W : Opens X) (V : Opens (opTop W)) :=
  (Γ (opTop V)).mapCochainComplexPlus.obj
    ((openRestriction V).mapCochainComplexPlus.obj (LW I W))

private def nestedSectionsIso (W : Opens X) (V : Opens (opTop W)) :
    nestedModel I W V ≅ CW I (middleOpen W V) :=
  openGlobalSectionCochainIso V (LW I W)

omit [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X] in
/-- Section restriction on the restricted ambient resolution is exactly
restriction from the larger to the smaller open in the original space. -/
private theorem nestedSectionRestriction_normalized (W : Opens X) (V : Opens (opTop W)) :
    openGlobalSectionCochainRestriction V (LW I W) ≫ (nestedSectionsIso I W V).hom =
      (openGlobalSectionCochainIso W (L I)).hom ≫ middleSectionRestriction I W V := by
  rw [show (nestedSectionsIso I W V).hom = (openGlobalSectionCochainIso V (LW I W)).hom from rfl,
    openGlobalSectionCochainRestriction_normalized]
  apply (CochainComplex.Plus.ι R).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  let F := (L I).obj.X n
  let E := W.isOpenEmbedding.functor
  have ht : E.obj ⊤ = W := by
    ext x
    constructor
    · rintro ⟨y,_,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩,trivial,rfl⟩
  let φ := (rationalGlobalSections_topIso (opTop W)).hom.app ((openRestriction W).obj F)
  change φ ≫ F.obj.map (E.map (homOfLE (le_top : V ≤ ⊤))).op =
    (φ ≫ F.obj.map (eqToHom (congrArg op ht))) ≫ F.obj.map (middleInclusion W V).op
  rw [Category.assoc, ← Functor.map_comp]
  congr 2

private def middlePullback (W : Opens X) (V : Opens (opTop W)) :
    plus (K W) ⟶ plus (K (middleOpen W V)) :=
  ⟨extendMap (Functor.singularPullback Q ((Opens.toTopCat X).map (middleInclusion W V))) e⟩

omit [MetrizableSpace X] in
private theorem c_middle_naturality (W : Opens X) (V : Opens (opTop W)) :
    middlePullback W V ≫ c I (middleOpen W V) = c I W ≫ middleSectionRestriction I W V := by
  let r := middleInclusion W V
  let t : G W ⟶ G (middleOpen W V) :=
    Functor.whiskerLeft (TopCat.Sheaf.forget R X) ((evaluation (Opens X)ᵒᵖ R).map r.op)
  let E₁ := mapExtendCanonicalIso (G W) I.cocomplex e
  let E₂ := mapExtendCanonicalIso (G (middleOpen W V)) I.cocomplex e
  have ht : (middleSectionRestriction I W V).hom =
      (t.mapHomologicalComplex (.up ℤ)).app (I.cocomplex.extend e) := by
    ext n
    rfl
  have hE : (middleSectionRestriction I W V).hom ≫ E₂.hom =
      E₁.hom ≫ extendMap ((t.mapHomologicalComplex (.up ℕ)).app I.cocomplex) e := by
    rw [ht]
    exact mapExtendCanonicalIso_natTrans (G W) I.cocomplex e t
  apply (CochainComplex.Plus.ι R).map_injective
  change extendMap (Functor.singularPullback Q ((Opens.toTopCat X).map r)) e ≫
    (extendMap (openToInjective I (middleOpen W V)) e ≫ E₂.inv) =
    (extendMap (openToInjective I W) e ≫ E₁.inv) ≫ (middleSectionRestriction I W V).hom
  apply (cancel_mono E₂.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hE, E₁.inv_hom_id_assoc, ← extendMap_comp, ← extendMap_comp]
  exact congrArg (extendMap · e) (openToInjective_naturality I r)

private abbrev LV (W : Opens X) (V : Opens (opTop W)) :=
  (openRestriction V).mapCochainComplexPlus.obj (LW I W)

omit [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X] in
private theorem nestedGlobalUnit_isIso (W : Opens X) (V : Opens (opTop W)) :
    IsIso ((Γ (opTop V)).rightDerivedFunctorPlusUnit.app (LV I W V)) := by
  have hF (n : ℤ) : ((LV I W V).obj.X n).IsFlasque := by
    let : Injective ((L I).obj.X n) := ((M I).terms.obj.X n).property
    let : ((L I).obj.X n).IsFlasque := injective_isFlasque _
    constructor
    intro U V f
    change Epi (((L I).obj.X n).obj.map _)
    infer_instance
  let s := Classical.choose (LV I W V).property
  let : (LV I W V).obj.IsStrictlyGE s := Classical.choose_spec (LV I W V).property
  exact globalSectionsUnit_isIso_of_flasque (LV I W V) s hF

private def δ₂ (W : Opens X) (V : Opens (opTop W)) :
    Qm.obj (plus (K (middleOpen W V))) ⟶ rationalSections (opTop V) :=
  Qm.map (c I (middleOpen W V) ≫ (nestedSectionsIso I W V).inv) ≫
    (Γ (opTop V)).rightDerivedFunctorPlusUnit.app (LV I W V) ≫
    (ΓD (opTop V)).map (restrictedOpenResolutionIso V (restrictedOpenResolutionIso W (a I))).hom

private theorem δ₂_isIso (W : Opens X) (V : Opens (opTop W)) :
    IsIso (δ₂ I W V) := by
  let : IsIso (Qm.map (c I (middleOpen W V))) :=
    Localization.inverts Qm (CochainComplex.Plus.quasiIso _) _ (c_isQuasiIso I (middleOpen W V))
  let : IsIso ((Γ (opTop V)).rightDerivedFunctorPlusUnit.app (LV I W V)) :=
    nestedGlobalUnit_isIso I W V
  unfold δ₂
  rw [Qm.map_comp]
  infer_instance

private theorem δ_middle_natural (W : Opens X) (V : Opens (opTop W)) :
    δ I W ≫ rationalSectionsRestriction V.inclusion' V.isOpenEmbedding =
      Qm.map (middlePullback W V) ≫ δ₂ I W V := by
  let t := openGlobalSectionCochainIso W (L I)
  let u := nestedSectionsIso I W V
  let j := openGlobalSectionCochainRestriction V (LW I W)
  have hn := rationalSectionsRestriction_cochainModel V (restrictedOpenResolutionIso W (a I))
  have h₀ : t.inv ≫ j = middleSectionRestriction I W V ≫ u.inv := by
    rw [← cancel_mono u.hom, Category.assoc, nestedSectionRestriction_normalized,
      Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (Qm.map (c I W ≫ t.inv) ≫ (Γ (opTop W)).rightDerivedFunctorPlusUnit.app (LW I W) ≫
    (ΓD (opTop W)).map (restrictedOpenResolutionIso W (a I)).hom) ≫ _ =
    Qm.map (middlePullback W V) ≫ Qm.map (c I (middleOpen W V) ≫ u.inv) ≫ _
  simp only [Category.assoc]
  rw [hn, ← Qm.map_comp_assoc, ← Qm.map_comp_assoc, Category.assoc (c I W), h₀]
  have hComp : c I W ≫ middleSectionRestriction I W V ≫ u.inv =
      middlePullback W V ≫ c I (middleOpen W V) ≫ u.inv := by
    rw [← Category.assoc, ← c_middle_naturality I W V, Category.assoc]
  exact congrArg (fun x => Qm.map x ≫ (Γ (opTop V)).rightDerivedFunctorPlusUnit.app (LV I W V) ≫
    (ΓD (opTop V)).map (restrictedOpenResolutionIso V (restrictedOpenResolutionIso W (a I))).hom) hComp

/-- The twice-restricted model on a smaller open, using only the original
ambient resolution to compute cohomology. -/
def nestedOpenBettiSheafIso (W : Opens X) (V : Opens (opTop W)) (n : ℕ) :
    Basic.singularCohomology Q (opTop (middleOpen W V)) n ≅
      rationalSheafCohomology (opTop V) (n : ℤ) (constantRationalSheaf (opTop V)) :=
  ι (middleOpen W V) n ≪≫ (H n).mapIso (@asIso _ _ _ _ (δ₂ I W V) (δ₂_isIso I W V))

private theorem ι_natural {U W : Opens X} (r : U ⟶ W) (n : ℕ) :
    let u := Functor.singularPullback Q ((Opens.toTopCat X).map r)
    (ι W n).hom ≫ (H n).map (Qm.map (show plus (K W) ⟶ plus (K U) from ⟨extendMap u e⟩)) =
      homologyMap u n ≫ (ι U n).hom := by
  intro u
  let A := (DerivedCategory.homologyFunctorFactors R (n : ℤ)).app ((K W).extend e)
  let B := (DerivedCategory.homologyFunctorFactors R (n : ℤ)).app ((K U).extend e)
  let E₀ := (K W).extendHomologyIso e (rfl : e.f n = (n : ℤ))
  let E₁ := (K U).extendHomologyIso e (rfl : e.f n = (n : ℤ))
  have hn : (H n).map (Qm.map (show plus (K W) ⟶ plus (K U) from ⟨extendMap u e⟩)) ≫ B.hom =
      A.hom ≫ homologyMap (extendMap u e) (n : ℤ) :=
    (DerivedCategory.homologyFunctorFactors R (n : ℤ)).hom.naturality (extendMap u e)
  have hE : homologyMap (extendMap u e) (n : ℤ) ≫ E₁.hom = E₀.hom ≫ homologyMap u n :=
    extendHomologyIso_hom_naturality u e (rfl : e.f n = (n : ℤ))
  apply (cancel_mono (B.hom ≫ E₁.hom)).mp
  change (E₀.inv ≫ A.inv) ≫ (H n).map (Qm.map (show plus (K W) ⟶ plus (K U) from ⟨extendMap u e⟩)) ≫ (B.hom ≫ E₁.hom) =
    (homologyMap u n ≫ E₁.inv ≫ B.inv) ≫ B.hom ≫ E₁.hom
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hn, A.inv_hom_id_assoc, hE, E₀.inv_hom_id_assoc]

/-- A second restriction agrees with the ordinary singular pullback
between the two ambient opens. -/
theorem bettiSheafIso_nested_restrict (W : Opens X) (V : Opens (opTop W)) (n : ℕ) :
    (openBettiSheafIso I W n).hom ≫ restrictCohomology V.inclusion' V.isOpenEmbedding (n : ℤ) =
      Functor.singularCohomologyPullback Q ((Opens.toTopCat X).map (middleInclusion W V)) n ≫
        (nestedOpenBettiSheafIso I W V n).hom := by
  let u := Functor.singularPullback Q ((Opens.toTopCat X).map (middleInclusion W V))
  have hnorm : (ι W n).hom ≫ (H n).map (Qm.map (middlePullback W V)) =
      homologyMap u n ≫ (ι (middleOpen W V) n).hom := ι_natural (middleInclusion W V) n
  change ((ι W n).hom ≫ (H n).map (δ I W)) ≫
      (H n).map (rationalSectionsRestriction V.inclusion' V.isOpenEmbedding) =
    homologyMap u n ≫ (ι (middleOpen W V) n).hom ≫ (H n).map (δ₂ I W V)
  rw [Category.assoc, ← (H n).map_comp, δ_middle_natural I W V,
    (H n).map_comp, ← Category.assoc, hnorm, Category.assoc]

#print axioms bettiSheafIso_nested_restrict

private def topOpenPointIso (X : TopCat.{0}) : opTop (⊤ : Opens X) ≅ X :=
  TopCat.isoOfHomeo {
    toEquiv := ⟨Subtype.val, fun x => ⟨x,trivial⟩, fun _ => rfl, fun _ => rfl⟩
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_id.subtype_mk _ }

/-- Compare native compact Betti cohomology with the constant sheaf. -/
def compactBettiSheafIso (n : ℕ) :
    Basic.singularCohomology Q X n ≅ rationalSheafCohomology X (n : ℤ) (constantRationalSheaf X) :=
  ((Functor.singularCohomologyFunctor Q n).mapIso (topOpenPointIso X).op) ≪≫ globalBettiSheafIso I n

theorem compactBettiSheafIso_restrict (W : Opens X) (n : ℕ) :
    (compactBettiSheafIso I n).hom ≫ restrictCohomology W.inclusion' W.isOpenEmbedding (n : ℤ) =
      Functor.singularCohomologyPullback Q W.inclusion' n ≫ (openBettiSheafIso I W n).hom := by
  have htop : incl W ≫ (topOpenPointIso X).hom = W.inclusion' := by ext x; rfl
  change Functor.singularCohomologyPullback Q (topOpenPointIso X).hom n ≫
    (globalBettiSheafIso I n).hom ≫ _ = _
  rw [bettiSheafIso_restrict, ← Category.assoc,
    ← Functor.singularCohomologyPullback_comp, htop]

/-- When a class dies upon two successive constant sheaf restrictions,
its singular Betti class dies on the actual nested open inclusion. -/
theorem singularRestriction_zero_of_nestedSheafRestriction_zero
    (W : Opens X) (V : Opens (opTop W)) (n : ℕ) (x : Basic.singularCohomology Q X n)
    (hx : restrictCohomology V.inclusion' V.isOpenEmbedding (n : ℤ)
      (restrictCohomology W.inclusion' W.isOpenEmbedding (n : ℤ) ((compactBettiSheafIso I n).hom x)) = 0) :
    Functor.singularCohomologyPullback Q (V.inclusion' ≫ W.inclusion') n x = 0 := by
  let U := middleOpen W V
  let k := (Opens.toTopCat X).map (middleInclusion W V)
  let e : opTop V ≅ opTop U :=
    TopCat.isoOfHomeo (OpenCochainPresheafComparison.nestedOpenHomeomorph W V)
  have hk : e.hom ≫ k = V.inclusion' := by ext x; rfl
  let h := (nestedOpenBettiSheafIso I W V n).hom
  have h₁ := ConcreteCategory.congr_hom (compactBettiSheafIso_restrict I W n) x
  have h₂ := ConcreteCategory.congr_hom (bettiSheafIso_nested_restrict I W V n)
    (Functor.singularCohomologyPullback Q W.inclusion' n x)
  change restrictCohomology W.inclusion' W.isOpenEmbedding (n : ℤ) ((compactBettiSheafIso I n).hom x) =
    (openBettiSheafIso I W n).hom (Functor.singularCohomologyPullback Q W.inclusion' n x) at h₁
  change restrictCohomology V.inclusion' V.isOpenEmbedding (n : ℤ)
    ((openBettiSheafIso I W n).hom (Functor.singularCohomologyPullback Q W.inclusion' n x)) =
     h (Functor.singularCohomologyPullback Q k n (Functor.singularCohomologyPullback Q W.inclusion' n x)) at h₂
  rw [h₁,h₂] at hx
  have h0 : Functor.singularCohomologyPullback Q k n
      (Functor.singularCohomologyPullback Q W.inclusion' n x) = 0 :=
    (ConcreteCategory.bijective_of_isIso h).1 (hx.trans (map_zero h.hom).symm)
  rw [← hk, Category.assoc, Functor.singularCohomologyPullback_comp, Functor.singularCohomologyPullback_comp]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h0, map_zero]

#print axioms compactBettiSheafIso_restrict
#print axioms singularRestriction_zero_of_nestedSheafRestriction_zero

/-- The absolute comparison and the one defining the actual Leray
stalk are the same comparison from the same ambient resolution. -/
theorem compactBettiSheafIso_eq_totalBettiSheafIso {B : TopCat.{0}} (f : X ⟶ B) (n : ℕ) :
    (compactBettiSheafIso I n).hom = (totalBettiSheafIso f I n).hom := by
  rw [totalBettiSheafIso_normalized_top]
  let U : Opens X := ⊤
  let K₀ := K U
  let C := rationalSheafSectionsComplex U I.cocomplex
  let u := openToInjective I U
  let σ := topGlobalSectionCochainIso (L I)
  let E := mapExtendCanonicalIso (G U) I.cocomplex e
  let z : (Γ X).mapCochainComplexPlus.obj (L I) ≅ plus C := sectionsExtendIso I.cocomplex
  let uZ : plus K₀ ⟶ plus C := ⟨extendMap u e⟩
  let h := Functor.singularCohomologyPullback Q (topOpenPointIso X).hom n
  let τ (J : CochainComplex.Plus R) := (DerivedCategory.homologyFunctorFactors R (n : ℤ)).app J.obj
  let hK := K₀.extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl
  let hC := C.extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl
  have hz : c I U ≫ σ.inv = uZ ≫ z.inv := by
    apply (cancel_mono z.hom).mp
    rw [Category.assoc uZ,z.inv_hom_id,Category.comp_id]
    apply (CochainComplex.Plus.ι R).map_injective
    simp only [Functor.map_comp,Category.assoc]
    rw [show (CochainComplex.Plus.ι R).map z.hom =
      σ.hom.hom ≫ E.hom from sectionsExtendIso_map_hom I.cocomplex]
    change (extendMap u e ≫ E.inv) ≫ σ.inv.hom ≫ (σ.hom.hom ≫ E.hom) =
      extendMap u e
    let σ₀ := (CochainComplex.Plus.ι R).mapIso σ
    change (extendMap u e ≫ E.inv) ≫ σ₀.inv ≫ σ₀.hom ≫ E.hom = _
    rw [σ₀.inv_hom_id_assoc,Category.assoc,E.inv_hom_id]
    exact Category.comp_id (extendMap u e)
  have hTop : h = (OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf.singularCohomologyPresheafTopIso Q X n).inv := rfl
  have himage : (a I).hom = (injectiveResolutionToSingle I).hom :=
    (injectiveResolutionToSingle_eq_constant I).symm
  have hnat := (DerivedCategory.homologyFunctorFactors R (n : ℤ)).hom.naturality uZ.hom
  have hnat' := (DerivedCategory.homologyFunctorFactors R (n : ℤ)).hom.naturality z.inv.hom
  change (H n).map (Qm.map uZ) ≫ (τ (plus C)).hom =
    (τ (plus K₀)).hom ≫ homologyMap uZ.hom (n : ℤ) at hnat
  change (H n).map (Qm.map z.inv) ≫ (τ ((Γ X).mapCochainComplexPlus.obj (L I))).hom =
    (τ (plus C)).hom ≫ homologyMap z.inv.hom (n : ℤ) at hnat'
  have ht : homologyMap uZ.hom (n : ℤ) ≫ hC.hom = hK.hom ≫ homologyMap u n :=
    extendHomologyIso_hom_naturality u e (rfl : e.f n = (n : ℤ))
  change h ≫ (hK.inv ≫ (τ (plus K₀)).inv) ≫ (H n).map (δ₀ I) = _
  change h ≫ (hK.inv ≫ (τ (plus K₀)).inv) ≫ (H n).map (Qm.map (c I U ≫ σ.inv) ≫
    (Γ X).rightDerivedFunctorPlusUnit.app (L I) ≫ (ΓD X).map (a I).hom) = _
  rw [hz,himage]
  simp only [Functor.map_comp,Category.assoc]
  rw [← (H n).map_comp]
  change h ≫ hK.inv ≫ (τ (plus K₀)).inv ≫ (H n).map (Qm.map uZ) ≫ (H n).map (Qm.map z.inv) ≫
      (H n).map (resolutionDerivedGlobalIso I).hom = _
  have hA : (τ (plus K₀)).inv ≫ (H n).map (Qm.map uZ) =
      homologyMap uZ.hom (n : ℤ) ≫ (τ (plus C)).inv := by
    apply (cancel_mono (τ (plus C)).hom).mp
    rw [Category.assoc,hnat,Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hB : (τ (plus C)).inv ≫ (H n).map (Qm.map z.inv) =
      homologyMap z.inv.hom (n : ℤ) ≫ (τ ((Γ X).mapCochainComplexPlus.obj (L I))).inv := by
    apply (cancel_mono (τ ((Γ X).mapCochainComplexPlus.obj (L I))).hom).mp
    rw [Category.assoc,hnat',Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hE : hK.inv ≫ homologyMap uZ.hom (n : ℤ) = homologyMap u n ≫ hC.inv := by
    apply (cancel_mono hC.hom).mp
    rw [Category.assoc,ht,Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [reassoc_of% hA,reassoc_of% hB,reassoc_of% hE,hTop]
  rfl

#print axioms compactBettiSheafIso_eq_totalBettiSheafIso

end
end MumfordUpstream.RationalBettiOpenRestriction
