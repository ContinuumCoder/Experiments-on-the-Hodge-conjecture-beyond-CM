import MumfordUpstream.CurveDirectImageStalkNaturality
import MumfordUpstream.RationalBettiOpenSquare

/-! The ordinary cohomology of the fixed direct-image model commutes
with native maps of derived direct images and evaluation at stalks. -/

namespace MumfordUpstream.CurveDirectImageBettiSheaf

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open Mumford.RationalOpenCochainComparison
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open MumfordUpstream.CurveMarkedOpenLeray MumfordUpstream.RationalResolutionDerivedGlobal
open MumfordUpstream.RationalDerivedConstantCochainPullback MumfordUpstream.RationalOpenCochainPullback
open MumfordUpstream.MapExtendHomologyCompatibility MumfordUpstream.RelativeSupportPullback
open MumfordUpstream.CurveDirectImageStalkNaturality MumfordUpstream.RationalBettiOpenSquare
open OAI.AlgebraicGeometry.ComplexMultiplication.HomologyFunctorCoherence
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev R := ModuleCat.{0} ℚ
private abbrev C (S : TopCat.{0}) := RationalSheaves S
local instance (S : TopCat.{0}) : HasDerivedCategory (C S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _

private abbrev P (S : TopCat.{0}) := TopCat.Sheaf.forget R S
private abbrev H (S : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.homologyFunctor (C S) n
private abbrev Q (S : TopCat.{0}) := DerivedCategory.Plus.Q (C := C S)
local instance (S : TopCat.{0}) : (P S).Additive where map_add := rfl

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


local instance : HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private abbrev Sh := presheafToSheaf (Opens.grothendieckTopology S) R
local instance : (Sh (S := S)).Additive := Functor.additive_of_preserves_binary_products _
local instance : (Sh (S := S)).PreservesHomology := by
  let : PreservesFiniteLimits (Sh (S := S)) :=
    inferInstanceAs (PreservesFiniteLimits (presheafToSheaf (Opens.grothendieckTopology S) R))
  let : PreservesFiniteColimits (Sh (S := S)) :=
    inferInstanceAs (PreservesFiniteColimits (presheafToSheaf (Opens.grothendieckTopology S) R))
  infer_instance

private def sheafificationCounit :
    F (S := S) ⋙ (Sh (S := S)).mapHomologicalComplex (.up ℤ) ≅ 𝟭 _ :=
  NatIso.mapHomologicalComplex (asIso (sheafificationAdjunction (Opens.grothendieckTopology S) R).counit)
    (.up ℤ) ≪≫ Functor.mapHomologicalComplexIdIso _ _

private theorem sourceRestriction_sheafModel (n : ℤ) :
    (H S n).map (sourceRestriction i f) ≫ (directImageSheafModelIso (i ≫ f) (mi I) n).hom =
      (directImageSheafModelIso f (mj J) n).hom ≫
        (Sh (S := S)).map (homologyMap ((F (S := S)).map (m i f J I).hom) n) := by
  let e₀ := pushedComplexIso f (mj J)
  let e₁ := pushedComplexIso (i ≫ f) (mi I)
  let B := H S n
  let G := Sh (S := S)
  let : G.Additive := Functor.additive_of_preserves_binary_products G
  let : G.PreservesZeroMorphisms := inferInstance
  let : G.PreservesHomology := inferInstanceAs ((Sh (S := S)).PreservesHomology)
  let K₀ := (K f J).obj
  let L₀ := (L i f I).obj
  let u := m i f J I
  let c₀ := (DerivedCategory.homologyFunctorFactors (C S) n).app K₀
  let c₁ := (DerivedCategory.homologyFunctorFactors (C S) n).app L₀
  let a₀ := (sheafificationCounit (S := S)).app K₀
  let a₁ := (sheafificationCounit (S := S)).app L₀
  let b₀ := (((F (S := S)).obj K₀).sc n).mapHomologyIso G
  let b₁ := (((F (S := S)).obj L₀).sc n).mapHomologyIso G
  let w := ((G.mapHomologicalComplex (.up ℤ)).map ((F (S := S)).map u.hom))
  have h₀ : sourceRestriction i f ≫ e₁.inv = e₀.inv ≫ (Q S).map u := by
    apply (cancel_mono e₁.hom).mp
    rw [Category.assoc,e₁.inv_hom_id,Category.comp_id,Category.assoc,directImageIso_map,
      e₀.inv_hom_id_assoc]
  have h₁ : B.map ((Q S).map u) ≫ c₁.hom = c₀.hom ≫ homologyMap u.hom n :=
    (DerivedCategory.homologyFunctorFactors (C S) n).hom.naturality u.hom
  have h₂ : homologyMap u.hom n ≫ homologyMap a₁.inv n =
      homologyMap a₀.inv n ≫ homologyMap w n := by
    rw [← homologyMap_comp,← homologyMap_comp]
    exact congrArg (fun z => homologyMap z n) ((sheafificationCounit (S := S)).inv.naturality u.hom)
  have h₃ : homologyMap w n ≫ b₁.hom =
      b₀.hom ≫ G.map (homologyMap ((F (S := S)).map u.hom) n) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor (S.Presheaf R) (.up ℤ) n).map ((F (S := S)).map u.hom)) G
  have he₀ : (directImageSheafModelIso f (mj J) n).hom =
      (B.map e₀.inv ≫ c₀.hom) ≫ homologyMap a₀.inv n ≫ b₀.hom := rfl
  have he₁ : (directImageSheafModelIso (i ≫ f) (mi I) n).hom =
      (B.map e₁.inv ≫ c₁.hom) ≫ homologyMap a₁.inv n ≫ b₁.hom := rfl
  rw [he₀,he₁]
  simp only [Category.assoc]
  rw [← B.map_comp_assoc,h₀,B.map_comp,Category.assoc,reassoc_of% h₁,reassoc_of% h₂,h₃]

private abbrev Coeff := ModuleCat.of ℚ ℚ
private abbrev XW (W : Opens S) := (Opens.map f).obj W
variable [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace U] [StronglyLocallyContractibleSpace U] [MetrizableSpace U]

/-- At the sheaf level the native restriction is the sheafification of
the literal ordinary pullback on each inverse image of a parameter open. -/
theorem sourceRestriction_BettiSheaf (n : ℕ)
    (v : fiberBettiPresheaf f n ⟶ fiberBettiPresheaf (i ≫ f) n)
    (hv : ∀ W : Opens S, v.app (op W) =
      Functor.singularCohomologyPullback Coeff (inverseImageOpenMap i (XW f W)) n) :
    (H S (n : ℤ)).map (sourceRestriction i f) ≫ (directImageBettiSheafIso (i ≫ f) I n).hom =
      (directImageBettiSheafIso f J n).hom ≫ (Sh (S := S)).map v := by
  let kx := directImageModelBettiPresheafIso f J n
  let ku := directImageModelBettiPresheafIso (i ≫ f) I n
  let w := homologyMap ((F (S := S)).map (m i f J I).hom) (n : ℤ)
  let a := directImageSheafModelIso f (mj J) (n : ℤ)
  let b := directImageSheafModelIso (i ≫ f) (mi I) (n : ℤ)
  let G := Sh (S := S)
  have hw : w ≫ ku.inv = kx.inv ≫ v := by
    apply (cancel_epi kx.hom).mp
    apply NatTrans.ext
    funext W
    change kx.hom.app W ≫ (w.app W ≫ ku.inv.app W) = kx.hom.app W ≫ (kx.inv.app W ≫ v.app W)
    have hvW : v.app W = Functor.singularCohomologyPullback Coeff
        (inverseImageOpenMap i (XW f W.unop)) n := hv W.unop
    rw [← Category.assoc,← sourceRestriction_BettiSection i f J I W.unop n,
      Category.assoc,ku.hom_inv_id_app,kx.hom_inv_id_app_assoc,← hvW]
    exact Category.comp_id (v.app W)
  change (H S (n : ℤ)).map (sourceRestriction i f) ≫ (b.hom ≫ G.map ku.inv) =
    (a.hom ≫ G.map kx.inv) ≫ G.map v
  rw [← Category.assoc,sourceRestriction_sheafModel,Category.assoc,Category.assoc,← G.map_comp,← G.map_comp,hw]

#print axioms sourceRestriction_BettiSheaf

/-- The native restriction, normalized to the ordinary Betti
restriction morphism on inverse images of opens. -/
theorem sourceRestriction_bettiSourceSheaf (n : ℕ) :
    (H S (n : ℤ)).map (sourceRestriction i f) ≫ (directImageBettiSheafIso (i ≫ f) I n).hom =
      (directImageBettiSheafIso f J n).hom ≫ (Sh (S := S)).map (bettiSourceRestriction i f n) :=
  sourceRestriction_BettiSheaf i f J I n (bettiSourceRestriction i f n) (fun _ => rfl)

#print axioms sourceRestriction_bettiSourceSheaf

end
end MumfordUpstream.CurveDirectImageBettiSheaf

