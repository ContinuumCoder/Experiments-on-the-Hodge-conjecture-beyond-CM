import MumfordUpstream.CurveMarkedOpenLeray
import MumfordUpstream.CurveFiberStalk
import MumfordUpstream.MapExtendHomologyCompatibility

/-! The ordinary cohomology of the fixed direct-image model commutes
with native maps of derived direct images and evaluation at stalks. -/

namespace MumfordUpstream.CurveDirectImageStalkNaturality

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open Mumford.RationalOpenCochainComparison
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open MumfordUpstream.CurveMarkedOpenLeray MumfordUpstream.RationalResolutionDerivedGlobal
open MumfordUpstream.RationalDerivedConstantCochainPullback MumfordUpstream.RationalOpenCochainPullback
open MumfordUpstream.MapExtendHomologyCompatibility MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicGeometry.ComplexMultiplication.HomologyFunctorCoherence
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000

private abbrev R := ModuleCat.{0} ℚ
private abbrev C (S : TopCat.{0}) := RationalSheaves S
local instance (S : TopCat.{0}) : HasDerivedCategory (C S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _

private abbrev P (S : TopCat.{0}) := TopCat.Sheaf.forget R S
private abbrev T {S : TopCat.{0}} (s : S) := stalkFunctor R s
private abbrev H (S : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.homologyFunctor (C S) n
private abbrev Q (S : TopCat.{0}) := DerivedCategory.Plus.Q (C := C S)
local instance (S : TopCat.{0}) : (P S).Additive where map_add := rfl
local instance {S : TopCat.{0}} (s : S) : PreservesFiniteLimits (T s) := by
  let F : ((Opens S)ᵒᵖ ⥤ R) ⥤ ((OpenNhds s)ᵒᵖ ⥤ R) :=
    (Functor.whiskeringLeft _ _ _).obj (OpenNhds.inclusion s).op
  exact comp_preservesFiniteLimits F (colim : ((OpenNhds s)ᵒᵖ ⥤ R) ⥤ _)

variable {X U S : TopCat.{0}} (i : U ⟶ X) (f : X ⟶ S)
  (J : InjectiveResolution (constantRationalSheaf X))
  (I : InjectiveResolution (constantRationalSheaf U))

private abbrev mj := ofInjectiveResolution X J
private abbrev mi := ofInjectiveResolution U I
private abbrev K := pushedComplex f (mj J)
private abbrev L := pushedComplex (i ≫ f) (mi I)
private abbrev F := (P S).mapHomologicalComplex (.up ℤ)
private abbrev m : K f J ⟶ L i f I := sourceRestrictionCochain i f J I

private theorem directImageIso_map :
    (Q S).map (m i f J I) ≫ (pushedComplexIso (i ≫ f) (mi I)).hom =
      (pushedComplexIso f (mj J)).hom ≫ sourceRestriction i f := by
  have e₀ : directImageFromInjectives f J = (pushedComplexIso f (mj J)).hom := by
    unfold directImageFromInjectives
    rw [injectiveResolutionToSingle_eq_constant]
    rfl
  have e₁ : directImageFromInjectives (i ≫ f) I = (pushedComplexIso (i ≫ f) (mi I)).hom := by
    unfold directImageFromInjectives
    rw [injectiveResolutionToSingle_eq_constant]
    rfl
  simpa only [e₀,e₁] using sourceRestriction_cochainModel i f J I

/-- A compatible cochain morphism on the fixed direct image
computes the same higher direct-image morphism on each stalk. -/
theorem sourceRestriction_stalkModel (n : ℤ) (s : S) :
    ((P S) ⋙ T s).map ((H S n).map (sourceRestriction i f)) ≫
      (directImageStalkModelIso (i ≫ f) (mi I) n s).hom =
    (directImageStalkModelIso f (mj J) n s).hom ≫
      (T s).map (homologyMap ((F (S := S)).map (m i f J I).hom) n) := by
  let e₀ := pushedComplexIso f (mj J)
  let e₁ := pushedComplexIso (i ≫ f) (mi I)
  let B := H S n
  let G := (P S) ⋙ T s
  let K₀ := (K f J).obj
  let L₀ := (L i f I).obj
  let u := m i f J I
  let c₀ := (DerivedCategory.homologyFunctorFactors (C S) n).app K₀
  let c₁ := (DerivedCategory.homologyFunctorFactors (C S) n).app L₀
  let a₀ := (K₀.sc n).mapHomologyIso G
  let a₁ := (L₀.sc n).mapHomologyIso G
  let b₀ := (((F (S := S)).obj K₀).sc n).mapHomologyIso (T s)
  let b₁ := (((F (S := S)).obj L₀).sc n).mapHomologyIso (T s)
  let w := homologyMap (((T s).mapHomologicalComplex (.up ℤ)).map ((F (S := S)).map u.hom)) n
  have h₀ : sourceRestriction i f ≫ e₁.inv = e₀.inv ≫ (Q S).map u := by
    apply (cancel_mono e₁.hom).mp
    rw [Category.assoc,e₁.inv_hom_id,Category.comp_id,Category.assoc,directImageIso_map,
      e₀.inv_hom_id_assoc]
  have h₁ : B.map ((Q S).map u) ≫ c₁.hom = c₀.hom ≫ homologyMap u.hom n :=
    (DerivedCategory.homologyFunctorFactors (C S) n).hom.naturality u.hom
  have h₂ : w ≫ a₁.hom = a₀.hom ≫ G.map (homologyMap u.hom n) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor (C S) (.up ℤ) n).map u.hom) G
  have h₃ : w ≫ b₁.hom = b₀.hom ≫ (T s).map (homologyMap ((F (S := S)).map u.hom) n) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor (S.Presheaf R) (.up ℤ) n).map ((F (S := S)).map u.hom)) (T s)
  have hA : G.map (homologyMap u.hom n) ≫ a₁.inv = a₀.inv ≫ w := by
    apply (cancel_mono a₁.hom).mp
    calc
      _ = G.map (homologyMap u.hom n) := by
        rw [Category.assoc,a₁.inv_hom_id]
        exact Category.comp_id _
      _ = _ := by rw [Category.assoc,h₂,a₀.inv_hom_id_assoc]
  change G.map (B.map (sourceRestriction i f)) ≫ G.map (B.map e₁.inv ≫ c₁.hom) ≫ a₁.inv ≫ b₁.hom =
    (G.map (B.map e₀.inv ≫ c₀.hom) ≫ a₀.inv ≫ b₀.hom) ≫
      (T s).map (homologyMap ((F (S := S)).map u.hom) n)
  rw [← G.map_comp_assoc,← B.map_comp_assoc,h₀,B.map_comp,Category.assoc,h₁]
  simp only [Functor.map_comp,Category.assoc]
  rw [reassoc_of% hA,h₃]

#print axioms sourceRestriction_stalkModel

private abbrev E := ComplexShape.embeddingUpNat
private abbrev Coeff := ModuleCat.of ℚ ℚ
private abbrev G {X : TopCat.{0}} (W : Opens X) := rationalSheafSections W
local instance {X : TopCat.{0}} (W : Opens X) : (G W).Additive where map_add := rfl

private abbrev ev {S : TopCat.{0}} (W : Opens S) := Stalk.presheafSectionFunctor (R := ℚ) W
local instance {S : TopCat.{0}} (W : Opens S) : (ev W).Additive where map_add := rfl
local instance {S : TopCat.{0}} (W : Opens S) : (ev W).PreservesZeroMorphisms where
  map_zero _ _ := rfl
local instance {S : TopCat.{0}} (W : Opens S) : PreservesFiniteLimits (ev W) :=
  inferInstanceAs (PreservesFiniteLimits ((evaluation (Opens S)ᵒᵖ R).obj (op W)))
local instance {S : TopCat.{0}} (W : Opens S) : PreservesFiniteColimits (ev W) :=
  inferInstanceAs (PreservesFiniteColimits ((evaluation (Opens S)ᵒᵖ R).obj (op W)))
local instance {S : TopCat.{0}} (W : Opens S) : (ev W).PreservesHomology := by
  let : PreservesFiniteLimits (ev W) :=
    inferInstanceAs (PreservesFiniteLimits ((evaluation (Opens S)ᵒᵖ R).obj (op W)))
  let : PreservesFiniteColimits (ev W) :=
    inferInstanceAs (PreservesFiniteColimits ((evaluation (Opens S)ᵒᵖ R).obj (op W)))
  infer_instance

private theorem homology_eval_naturality {S : TopCat.{0}} {A B : CochainComplex (S.Presheaf R) ℤ}
    (u : A ⟶ B) (W : Opens S) (n : ℤ) :
    homologyMap (((ev W).mapHomologicalComplex (.up ℤ)).map u) n ≫ ((B.sc n).mapHomologyIso (ev W)).hom =
      ((A.sc n).mapHomologyIso (ev W)).hom ≫ (homologyMap u n).app (op W) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map u) (ev W)
private abbrev XW (W : Opens S) := (Opens.map f).obj W
private abbrev UW (W : Opens S) := (Opens.map (i ≫ f)).obj W
private abbrev PF := rationalSheafPushforward i
local instance : (PF i).Additive where map_add := rfl

private theorem sourceRestriction_openCochain_normalized (W : Opens S) :
    ((ev W).mapHomologicalComplex (.up ℤ)).map ((F (S := S)).map (m i f J I).hom) ≫
      (mapExtendCanonicalIso (G (UW i f W)) I.cocomplex E).hom =
    (mapExtendCanonicalIso (G (XW f W)) J.cocomplex E).hom ≫
      extendMap (((G (XW f W)).mapHomologicalComplex (.up ℕ)).map (injectiveCochainPullback i I J)) E := by
  let G₀ := G (XW f W)
  let G₁ := G (UW i f W)
  let M := ((PF i).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let d := injectiveCochainPullback i I J
  let z := integerCochainPullback i I J
  let k := mapExtendCanonicalIso (PF i) I.cocomplex E
  let R₀ := (G₀.mapHomologicalComplex (.up ℤ))
  have hZ : z.hom = extendMap d E ≫ k.inv := rfl
  have hMap :
      ((ev W).mapHomologicalComplex (.up ℤ)).map ((F (S := S)).map (m i f J I).hom) = R₀.map z.hom := by
    apply HomologicalComplex.Hom.ext
    funext n
    let σ := mapCochainComplexPlusCompNatIso (PF i) (rationalSheafPushforward f) (rationalSheafPushforwardCompIso i f)
    have hm : (m i f J I).hom = ((rationalSheafPushforward f).mapHomologicalComplex (.up ℤ)).map z.hom ≫
        (σ.hom.app (injectiveResolutionPlus I)).hom := rfl
    rw [hm,Functor.map_comp,Functor.map_comp,comp_f]
    change G₀.map (z.hom.f n) ≫
      (ev W).map ((P S).map ((σ.hom.app (injectiveResolutionPlus I)).hom.f n)) = G₀.map (z.hom.f n)
    rw [mapCochainComplexPlusCompNatIso_hom_f]
    have hId : (rationalSheafPushforwardCompIso i f).hom.app ((injectiveResolutionPlus I).obj.X n) =
        𝟙 ((rationalSheafPushforward (i ≫ f)).obj ((injectiveResolutionPlus I).obj.X n)) := rfl
    rw [hId]
    let E₀ := P S ⋙ ev W
    exact (congrArg (G₀.map (z.hom.f n) ≫ ·) (E₀.map_id _)).trans (Category.comp_id _)
  have hComp := mapExtendCanonicalIso_composition (PF i) I.cocomplex E G₀
  have h' : R₀.map k.inv ≫ (mapExtendCanonicalIso G₁ I.cocomplex E).hom =
      (mapExtendCanonicalIso G₀ M E).hom := by
    apply (cancel_epi (R₀.map k.hom)).mp
    rw [← Category.assoc,← R₀.map_comp,k.hom_inv_id,R₀.map_id,Category.id_comp]
    exact hComp.symm
  rw [hMap,hZ,R₀.map_comp,Category.assoc,h',mapExtendCanonicalIso_naturality]

#print axioms sourceRestriction_openCochain_normalized

variable [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace U] [StronglyLocallyContractibleSpace U] [MetrizableSpace U]

/-- On inverse images of every parameter open, the actual
direct-image model morphism computes ordinary singular pullback. -/
theorem sourceRestriction_BettiSection (W : Opens S) (n : ℕ) :
    Functor.singularCohomologyPullback Coeff (inverseImageOpenMap i (XW f W)) n ≫
      (directImageModelBettiPresheafIso (i ≫ f) I n).hom.app (op W) =
    (directImageModelBettiPresheafIso f J n).hom.app (op W) ≫
      (homologyMap ((F (S := S)).map (m i f J I).hom) (n : ℤ)).app (op W) := by
  let X₀ := XW f W
  let U₀ := UW i f W
  let Lx := rationalSheafSectionsComplex X₀ J.cocomplex
  let Lu := rationalSheafSectionsComplex U₀ I.cocomplex
  let kx := directImageModelBettiPresheafIso f J n
  let ku := directImageModelBettiPresheafIso (i ≫ f) I n
  let ex := sectionModelCohomologyIso f (mj J) W (n : ℤ)
  let eu := sectionModelCohomologyIso (i ≫ f) (mi I) W (n : ℤ)
  let x := mapExtendCanonicalIso (G X₀) J.cocomplex E
  let u := mapExtendCanonicalIso (G U₀) I.cocomplex E
  let j := ((F (S := S)).map (m i f J I).hom)
  let q := homologyMap (((ev W).mapHomologicalComplex (.up ℤ)).map j) (n : ℤ)
  let v := ((G X₀).mapHomologicalComplex (.up ℕ)).map (injectiveCochainPullback i I J)
  let hx := Lx.extendHomologyIso E (rfl : E.f n = (n : ℤ))
  let hu := Lu.extendHomologyIso E (rfl : E.f n = (n : ℤ))
  have h₁ : ex.hom ≫ (homologyMap j (n : ℤ)).app (op W) = q ≫ eu.hom :=
    (homology_eval_naturality j W (n : ℤ)).symm
  have h₂' : x.inv ≫ (((ev W).mapHomologicalComplex (.up ℤ)).map j) = extendMap v E ≫ u.inv := by
    apply (cancel_mono u.hom).mp
    have h₂ := sourceRestriction_openCochain_normalized i f J I W
    rw [Category.assoc,h₂,x.inv_hom_id_assoc,Category.assoc,u.inv_hom_id]
    exact (Category.comp_id (extendMap v E)).symm
  have h₃ : hx.inv ≫ homologyMap (extendMap v E) (n : ℤ) = homologyMap v n ≫ hu.inv := by
    apply (cancel_mono hu.hom).mp
    have hNat : homologyMap (extendMap v E) (n : ℤ) ≫ hu.hom = hx.hom ≫ homologyMap v n :=
      extendHomologyIso_hom_naturality v E (rfl : E.f n = (n : ℤ))
    rw [Category.assoc,hNat,hx.inv_hom_id_assoc,Category.assoc,hu.inv_hom_id]
    exact (Category.comp_id _).symm
  have h₄ : Functor.singularCohomologyPullback Coeff (inverseImageOpenMap i X₀) n ≫
      homologyMap (openToInjective I U₀) n =
        homologyMap (openToInjective J X₀) n ≫ homologyMap v n := openToInjective_pullback i I J X₀ n
  apply (cancel_mono eu.inv).mp
  change (Functor.singularCohomologyPullback Coeff (inverseImageOpenMap i X₀) n ≫ ku.hom.app (op W)) ≫ eu.inv =
    (kx.hom.app (op W) ≫ (homologyMap j (n : ℤ)).app (op W)) ≫ eu.inv
  simp only [Category.assoc]
  rw [directImageModelBettiSection_normalized]
  have h' : (homologyMap j (n : ℤ)).app (op W) ≫ eu.inv = ex.inv ≫ q := by
    apply (cancel_mono eu.hom).mp
    rw [Category.assoc,eu.inv_hom_id,Category.comp_id,Category.assoc,← h₁,ex.inv_hom_id_assoc]
  rw [h',← Category.assoc (kx.hom.app (op W)),directImageModelBettiSection_normalized]
  simp only [Category.assoc]
  change _ = homologyMap (openToInjective J X₀) n ≫ hx.inv ≫ homologyMap x.inv (n : ℤ) ≫
    homologyMap (((ev W).mapHomologicalComplex (.up ℤ)).map j) (n : ℤ)
  rw [← homologyMap_comp,h₂',homologyMap_comp,reassoc_of% h₃,← reassoc_of% h₄]

#print axioms sourceRestriction_BettiSection


/-- The continuous map on geometric fibres over the same point. -/
def sourceRestriction_fibreMap (s : S) : fiberSpace (i ≫ f) s ⟶ fiberSpace f s :=
  TopCat.ofHom ⟨fun x => ⟨i x.val,x.property⟩,
    (i.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private abbrev fibrePull (s : S) (n : ℕ) :=
  Functor.singularCohomologyPullback Coeff (sourceRestriction_fibreMap i f s) n

private theorem sourceRestriction_BettiGerm (n : ℕ) (s : S) :
    (T s).map (homologyMap ((F (S := S)).map (m i f J I).hom) (n : ℤ)) ≫
        (T s).map (directImageModelBettiPresheafIso (i ≫ f) I n).inv ≫ stalkToFiberBetti (i ≫ f) s n =
    (T s).map (directImageModelBettiPresheafIso f J n).inv ≫
      stalkToFiberBetti f s n ≫ fibrePull i f s n := by
  let kx := directImageModelBettiPresheafIso f J n
  let ku := directImageModelBettiPresheafIso (i ≫ f) I n
  let v := homologyMap ((F (S := S)).map (m i f J I).hom) (n : ℤ)
  let τ := stalkToFiberBetti (i ≫ f) s n
  let t := stalkToFiberBetti f s n
  let a := fibrePull i f s n
  apply (cancel_epi ((T s).mapIso kx).hom).mp
  change (T s).map kx.hom ≫ ((T s).map v ≫ (T s).map ku.inv ≫ τ) =
    ((T s).mapIso kx).hom ≫ ((T s).mapIso kx).inv ≫ t ≫ a
  rw [Iso.hom_inv_id_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨W,hs,y,rfl⟩ := (fiberBettiPresheaf f n).exists_germ_eq x
  let z := Functor.singularCohomologyPullback Coeff (inverseImageOpenMap i (XW f W)) n
  have hv : kx.hom.app (op W) ≫ v.app (op W) ≫ ku.inv.app (op W) = z := by
    rw [← Category.assoc,← sourceRestriction_BettiSection i f J I W n,Category.assoc,
      ku.hom_inv_id_app]
    exact Category.comp_id z
  let gx := (fiberBettiPresheaf f n).germ W s hs
  let gu := (fiberBettiPresheaf (i ≫ f) n).germ W s hs
  have he : gx ≫ (T s).map kx.hom ≫ (T s).map v ≫ (T s).map ku.inv = z ≫ gu := by
    rw [stalkFunctor_map_germ_assoc W s hs kx.hom,stalkFunctor_map_germ_assoc W s hs v,
      stalkFunctor_map_germ W s hs ku.inv]
    exact (Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ gu) hv))
  have hf : (fiberToOpen (i ≫ f) s W hs) ≫ inverseImageOpenMap i (XW f W) =
      sourceRestriction_fibreMap i f s ≫ fiberToOpen f s W hs := rfl
  have hz : z ≫ Functor.singularCohomologyPullback Coeff (fiberToOpen (i ≫ f) s W hs) n =
      Functor.singularCohomologyPullback Coeff (fiberToOpen f s W hs) n ≫ a := by
    rw [← Functor.singularCohomologyPullback_comp, ← Functor.singularCohomologyPullback_comp,hf]
  have hG :
      gx ≫ (T s).map kx.hom ≫ (T s).map v ≫ (T s).map ku.inv ≫ τ =
      gx ≫ t ≫ a := by
    have hP := congrArg (· ≫ τ) he
    simp only [Category.assoc] at hP
    rw [hP,germ_stalkToFiberBetti,reassoc_of% (germ_stalkToFiberBetti f s n W hs),hz]
  exact ConcreteCategory.congr_hom hG y

/-- On geometric fibres the native higher direct-image map is
literal singular cohomology pullback along the map of fibres. -/
theorem sourceRestriction_stalkToFibre (n : ℕ) (s : S) :
    ((P S) ⋙ T s).map ((H S (n : ℤ)).map (sourceRestriction i f)) ≫ derivedStalkToFiberBetti (i ≫ f) I n s =
      derivedStalkToFiberBetti f J n s ≫ fibrePull i f s n := by
  have h := sourceRestriction_stalkModel i f J I (n : ℤ) s
  let u := (T s).map (directImageModelBettiPresheafIso (i ≫ f) I n).inv ≫ stalkToFiberBetti (i ≫ f) s n
  change ((P S) ⋙ T s).map ((H S (n : ℤ)).map (sourceRestriction i f)) ≫
      (directImageStalkModelIso (i ≫ f) (mi I) (n : ℤ) s).hom ≫ u = _
  rw [← Category.assoc, h, Category.assoc]
  unfold derivedStalkToFiberBetti
  simp only [Category.assoc]
  rw [sourceRestriction_BettiGerm i f J I n s]
  rfl

#print axioms sourceRestriction_stalkToFibre

section OverEndomorphism

private theorem directImageStalkToFibre_transport {a b : X ⟶ S} (h : a = b) (n : ℕ) (s : S) :
    ((P S) ⋙ T s).map ((H S (n : ℤ)).map (eqToHom (congrArg directImageConstant h))) ≫
      derivedStalkToFiberBetti b J n s =
    derivedStalkToFiberBetti a J n s ≫ Functor.singularCohomologyPullback Coeff
      (eqToHom (congrArg (fun v => fiberSpace v s) h.symm)) n := by
  subst b
  change ((P S) ⋙ T s).map ((H S (n : ℤ)).map (𝟙 (directImageConstant a))) ≫
    derivedStalkToFiberBetti a J n s = derivedStalkToFiberBetti a J n s ≫
      Functor.singularCohomologyPullback Coeff (𝟙 (fiberSpace a s)) n
  rw [(H S (n : ℤ)).map_id,((P S) ⋙ T s).map_id,Category.id_comp]
  rw [show Functor.singularCohomologyPullback Coeff (𝟙 (fiberSpace a s)) n = 𝟙 _ from
    (Functor.singularCohomologyFunctor Coeff n).map_id _]
  exact (Category.comp_id (derivedStalkToFiberBetti a J n s)).symm

variable (d : X ⟶ X) (hd : d ≫ f = f)

/-- The actual fibre sign is the restriction of its total-space
endomorphism over the base. -/
def fibreEndomorphism (s : S) : fiberSpace f s ⟶ fiberSpace f s :=
  TopCat.ofHom ⟨fun x => ⟨d x.val,(ConcreteCategory.congr_hom hd x.val).trans x.property⟩,
    (d.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

include hd in
/-- Sign transport on the native higher direct-image stalk agrees
with the geometric sign on the fibre. -/
theorem sourceOverEndomorphism_stalkToFibre (n : ℕ) (s : S) :
    ((P S) ⋙ T s).map ((H S (n : ℤ)).map (sourceOverEndomorphism f d hd)) ≫
      derivedStalkToFiberBetti f J n s =
    derivedStalkToFiberBetti f J n s ≫
      Functor.singularCohomologyPullback Coeff (fibreEndomorphism f d hd s) n := by
  let φ := eqToHom (congrArg (fun v => fiberSpace v s) hd.symm)
  have hφ : φ ≫ sourceRestriction_fibreMap d f s = fibreEndomorphism f d hd s := by
    apply TopCat.ext
    intro x
    apply Subtype.ext
    change d ((φ x).val) = d x.val
    congr 1
    have ht {a b : X ⟶ S} (h : a = b) (y : fiberSpace b s) :
        ((eqToHom (congrArg (fun v => fiberSpace v s) h.symm) y).val : X) = y.val := by
      subst b
      rfl
    exact ht hd x
  rw [sourceOverEndomorphism,Functor.map_comp,Functor.map_comp,Category.assoc,
    directImageStalkToFibre_transport J hd n s,← Category.assoc,
    sourceRestriction_stalkToFibre d f J J n s,Category.assoc,← Functor.singularCohomologyPullback_comp,hφ]

#print axioms sourceOverEndomorphism_stalkToFibre

end OverEndomorphism

end
end MumfordUpstream.CurveDirectImageStalkNaturality
