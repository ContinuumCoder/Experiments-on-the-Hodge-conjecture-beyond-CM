import MumfordUpstream.CurveSurfacePresheafNormalization
import MumfordUpstream.CurveSurfaceSheafComparisonCochain
import MumfordUpstream.CurveFiberStalk

/-! Evaluation and integer extension recover the same ordinary
presheaf comparison in the two models of the higher direct image. -/

namespace MumfordUpstream.CurveSurfaceBettiPresheafComparison

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex Functor
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk Mumford.RationalOpenCochainComparison
open MumfordUpstream.CurveBettiCochainModel MumfordUpstream.CurveSurfacePresheafNormalization
open MumfordUpstream.CurveSurfaceSheafComparisonCochain MumfordUpstream.MapExtendHomologyCompatibility
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev E := ComplexShape.embeddingUpNat
private abbrev R := ModuleCat.{0} ℚ
private abbrev C (S : TopCat.{0}) := RationalSheaves S
private abbrev Ev {S : TopCat.{0}} (U : Opens S) := Stalk.presheafSectionFunctor (R := ℚ) U
local instance surfaceComparisonEvalAdd {S : TopCat.{0}} (U : Opens S) : (Ev U).Additive where
  map_add := rfl
local instance surfaceComparisonEvalZero {S : TopCat.{0}} (U : Opens S) : (Ev U).PreservesZeroMorphisms where
  map_zero _ _ := rfl
local instance surfaceComparisonEvalLimit {S : TopCat.{0}} (U : Opens S) : PreservesFiniteLimits (Ev U) :=
  inferInstanceAs (PreservesFiniteLimits ((evaluation (Opens S)ᵒᵖ R).obj (op U)))
local instance surfaceComparisonEvalColimit {S : TopCat.{0}} (U : Opens S) : PreservesFiniteColimits (Ev U) :=
  inferInstanceAs (PreservesFiniteColimits ((evaluation (Opens S)ᵒᵖ R).obj (op U)))
local instance surfaceComparisonEvalHomology {S : TopCat.{0}} (U : Opens S) : (Ev U).PreservesHomology := by
  let : PreservesFiniteLimits (Ev U) := surfaceComparisonEvalLimit U
  let : PreservesFiniteColimits (Ev U) := surfaceComparisonEvalColimit U
  infer_instance

variable {X S : TopCat.{0}} (f : X ⟶ S)

private abbrev L := bettiPresheafComplex f
private abbrev LN (U : Opens S) := ((Ev U).mapHomologicalComplex (.up ℕ)).obj (L f)
private abbrev ψ (U : Opens S) := mapExtendCanonicalIso (Ev U) (L f) E
private abbrev m (U : Opens S) := ((L f).extend E |>.sc 4).mapHomologyIso (Ev U)
private abbrev n (U : Opens S) := ((L f).sc 4).mapHomologyIso (Ev U)
private abbrev E₁ := (L f).extendHomologyIso E (rfl : E.f 4 = (4 : ℤ))
private abbrev E₂ (U : Opens S) := (LN f U).extendHomologyIso E (rfl : E.f 4 = (4 : ℤ))

/-- The target Betti comparison is precisely integer extension
followed by evaluation in the unshifted presheaf complex. -/
theorem targetBettiPresheafIso_hom_app (U : Opens S) :
    (targetBettiPresheafIso f).hom.app (op U) ≫ (n f U).hom = (E₁ f).hom.app (op U) := by
  apply (cancel_epi (m f U).hom).mp
  change (m f U).hom ≫ (((m f U).inv ≫ homologyMap (ψ f U).hom 4 ≫ (E₂ f U).hom) ≫ (n f U).hom) =
    (m f U).hom ≫ (E₁ f).hom.app (op U)
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  exact mapExtend_homology (Ev U) (L f) E (rfl : E.f 4 = (4 : ℤ))

private theorem mapHomologyEval_naturality {L M : CochainComplex (S.Presheaf R) ℕ}
    (a : L ⟶ M) (U : Opens S) :
    homologyMap (((Ev U).mapHomologicalComplex (.up ℕ)).map a) 4 ≫ ((M.sc 4).mapHomologyIso (Ev U)).hom =
      ((L.sc 4).mapHomologyIso (Ev U)).hom ≫ (homologyMap a 4).app (op U) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ 4).map a) (Ev U)

variable [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (I : InjectiveResolution (constantRationalSheaf X))

private abbrev F := rationalSheafPushforward f ⋙ TopCat.Sheaf.forget R S
local instance surfaceComparisonUnderlyingAdd : (F f).Additive where map_add := rfl
private abbrev K := ((F f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
private abbrev q := mapExtendCanonicalIso (F f) I.cocomplex E

/-- The extended cochain comparison takes each ordinary Betti class
to exactly the model presheaf class of its injective image. -/
theorem extendedBettiPresheafComparison_homology :
    (targetBettiPresheafIso f).inv ≫ homologyMap (extendedBettiPresheafComparison f I) 4 =
      (directImageModelBettiPresheafIso f I 4).hom := by
  let u := toInjectivePresheaf f I
  let v := extendMap u E
  let e := (K f I).extendHomologyIso E (rfl : E.f 4 = (4 : ℤ))
  let j := (q f I)
  have hN : homologyMap v 4 ≫ e.hom = (E₁ f).hom ≫ homologyMap u 4 :=
    extendHomologyIso_hom_naturality u E (rfl : E.f 4 = (4 : ℤ))
  apply NatTrans.ext
  funext W
  let U := W.unop
  let x := targetBettiPresheafIso f
  let y := (K f I).sc 4 |>.mapHomologyIso (Ev U)
  let α := homologyMap ((Ev U).mapHomologicalComplex (.up ℕ) |>.map u) 4
  have hA : x.inv.app W ≫ (E₁ f).hom.app W = (n f U).hom := by
    have h := targetBettiPresheafIso_hom_app f U
    change x.hom.app W ≫ (n f U).hom = (E₁ f).hom.app W at h
    rw [← h,x.inv_hom_id_app_assoc]
  have hC : (n f U).hom ≫ (homologyMap u 4).app W = α ≫ y.hom :=
    (mapHomologyEval_naturality u U).symm
  have hn : (homologyMap v 4).app W = (E₁ f).hom.app W ≫ (homologyMap u 4).app W ≫ e.inv.app W := by
    have a₀ := NatTrans.congr_app hN W
    change (homologyMap v 4).app W ≫ e.hom.app W = (E₁ f).hom.app W ≫ (homologyMap u 4).app W at a₀
    apply (cancel_mono (e.hom.app W)).mp
    rw [a₀]
    simp only [Category.assoc,e.inv_hom_id_app,Category.comp_id]
  change x.inv.app W ≫ (homologyMap (v ≫ j.inv) 4).app W =
    α ≫ y.hom ≫ e.inv.app W ≫ (homologyMap j.inv 4).app W
  rw [homologyMap_comp,NatTrans.comp_app,hn,← Category.assoc (x.inv.app W)]
  simp only [Category.assoc]
  rw [reassoc_of% hA,reassoc_of% hC]

#print axioms extendedBettiPresheafComparison_homology

end
end MumfordUpstream.CurveSurfaceBettiPresheafComparison
