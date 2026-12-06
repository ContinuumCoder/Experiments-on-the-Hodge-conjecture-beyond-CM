import MumfordUpstream.GlobalBettiCupPresheaf
import MumfordUpstream.CurveFibreClassContinuation

/-! Cup with a total-space Betti class is a morphism of higher direct
images. Its map on every stalk is cup with the actual fibre class. -/

namespace Mumford.CurveFiberStalk

open CategoryTheory TopologicalSpace TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.FiberBettiStalk
open Mumford.SimplyConnectedLocalSheaf
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

local instance cupDerivedCategory (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev R {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj (directImageConstant f)
private abbrev P := @fiberBettiPresheaf
private abbrev J (S : TopCat.{0}) := Opens.grothendieckTopology S
private abbrev T {S : TopCat.{0}} (s : S) := stalkFunctor Coeff s

variable {X S : TopCat.{0}} {f : X ⟶ S}
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (I : InjectiveResolution (constantRationalSheaf X)) {p q : ℕ}
  (c : Basic.singularCohomology Q X q)

def directImageCupGlobalBetti : R f p ⟶ R f (p + q) :=
  (directImageBettiSheafIso f I p).hom ≫
    (presheafToSheaf (J S) Coeff).map (cupGlobalBetti f c) ≫
    (directImageBettiSheafIso f I (p + q)).inv

private theorem directImageCupGlobalBetti_unit :
    bettiPresheafToDirectImage (f := f) I p ≫ (directImageCupGlobalBetti I c).hom =
      cupGlobalBetti f c ≫ bettiPresheafToDirectImage (f := f) I (p + q) := by
  let F := TopCat.Sheaf.forget Coeff S
  let G := presheafToSheaf (J S) Coeff
  let e := directImageBettiSheafIso f I p
  let e' := directImageBettiSheafIso f I (p + q)
  let μ : P f p ⟶ P f (p + q) := cupGlobalBetti f c
  change (toSheafify (J S) (P f p) ≫ F.map e.inv) ≫ F.map (e.hom ≫ G.map μ ≫ e'.inv) =
    μ ≫ toSheafify (J S) (P f (p + q)) ≫ F.map e'.inv
  rw [Category.assoc, ← F.map_comp, Iso.inv_hom_id_assoc, F.map_comp, ← Category.assoc]
  have h : toSheafify (J S) (P f p) ≫ F.map (G.map μ) =
      μ ≫ toSheafify (J S) (P f (p + q)) := (toSheafify_naturality (J S) μ).symm
  rw [h, Category.assoc]

theorem directImageCupGlobalBetti_fibre (s : S) (v : directImageStalk f p s) :
    derivedStalkToFiberBetti f I (p + q) s
      ((rationalStalkFunctor s).map (directImageCupGlobalBetti I c) v) =
    singularCohomologyCup (R := ℚ) (fiberSpace f s) p q (derivedStalkToFiberBetti f I p s v)
      (PB (fiberInclusion f s) q c) := by
  let e := directImageBettiStalkIso f I p s
  let e' := directImageBettiStalkIso f I (p + q) s
  have h := congrArg ((T s).map) (directImageCupGlobalBetti_unit (f := f) (p := p) I c)
  have hUnit : e.inv ≫ (rationalStalkFunctor s).map (directImageCupGlobalBetti I c) =
      (T s).map (cupGlobalBetti f c) ≫ e'.inv := by
    rw [(T s).map_comp,(T s).map_comp,bettiPresheafToDirectImage_stalk,
      bettiPresheafToDirectImage_stalk] at h
    exact h
  have hComm : (rationalStalkFunctor s).map (directImageCupGlobalBetti I c) ≫ e'.hom =
      e.hom ≫ (T s).map (cupGlobalBetti f c) := by
    rw [← e.hom_inv_id_assoc ((rationalStalkFunctor s).map (directImageCupGlobalBetti I c) ≫ e'.hom),
      ← Category.assoc e.inv, hUnit, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hElt := ConcreteCategory.congr_hom hComm v
  change _ = _
  rw [show derivedStalkToFiberBetti f I (p + q) s = e'.hom ≫ stalkToFiberBetti f s (p + q) from rfl,
    ConcreteCategory.comp_apply]
  rw [show e'.hom ((rationalStalkFunctor s).map (directImageCupGlobalBetti I c) v) =
    (T s).map (cupGlobalBetti f c) (e.hom v) from hElt]
  exact cupGlobalBetti_stalk f c s (e.hom v)

#print axioms directImageCupGlobalBetti_fibre

end

end Mumford.CurveFiberStalk
