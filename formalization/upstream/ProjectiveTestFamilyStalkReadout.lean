import MumfordUpstream.ParabolicCompactJointTest
import MumfordUpstream.ProjectiveSmoothFibreBettiBound
import MumfordUpstream.FamilyBettiPullbackFibre

/-! The native fourth direct-image test morphism is ordinary Betti
pullback on the actual projective scalar fibre. -/

namespace MumfordUpstream.PrincipalCurveFibre

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Betti Mumford.CurveDerivedPushforward Mumford.DeligneIntersectionComplex
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open MumfordUpstream.FamilyBettiPullback MumfordUpstream.RationalDirectImageOpenBaseChange
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.PiExponent

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev B := Over.mk (ProjectiveLine.structureMap ℂ)
private abbrev top := schemeComplexPointsFunctor.obj
private abbrev map {X Y : Over ProjectiveSpace.complexBase} (f : X ⟶ Y) := schemeComplexPointsFunctor.map f
private abbrev Op {Z : TopCat.{0}} (U : Opens Z) := (Opens.toTopCat Z).obj U
private abbrev pb := @Functor.singularCohomologyPullback ℚ _ Q
local instance projectiveTestFibreSeparated : IsSeparated B.hom :=
  inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))
local instance projectiveTestFibreDerived (S : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _

variable {W R : Variety} (f : W.toOver ⟶ B) (a : R.toOver ⟶ W.toOver)
  (V : Opens (top B)) (t : V)

private abbrev g := a ≫ f
private abbrev X := Op ((Opens.map (map f)).obj V)
private abbrev Y := Op ((Opens.map (map (g f a))).obj V)
private abbrev w : map a ≫ map f = map (g f a) := (schemeComplexPointsFunctor.map_comp _ _).symm
private abbrev q := mapOnPreimages (map a) (w f a) V
private abbrev hq := mapOnPreimages_over (map a) (w f a) V
private abbrev f₀ := restrictedMap (map f) V
private abbrev g₀ := restrictedMap (map (g f a)) V

def projectiveScalarFibreAnalyticIso {W : Variety} (f : W.toOver ⟶ B) (V : Opens (top B)) (t : V) :
    top (actualComplexFibre f t.val) ≅ fiberSpace (f₀ f V) t :=
  TopCat.isoOfHomeo (scalarFibreHomeomorph f V t)

private abbrev scalarTopIso {W : Variety} (f : W.toOver ⟶ B) (V : Opens (top B)) (t : V) :=
  projectiveScalarFibreAnalyticIso f V t

private theorem scalarFibreHomeomorph_naturality :
    (scalarTopIso (g f a) V t).hom ≫
      familyFibreMap (q f a V) (hq f a V) t =
    map (complexFibreMap f t.val a) ≫ (scalarTopIso f V t).hom := by
  ext z
  change map a (map (complexFibreProjection (g f a) t.val) z) =
    map (complexFibreProjection f t.val) (map (complexFibreMap f t.val a) z)
  have h := complexFibreMap_projection f t.val a
  exact congrArg (fun k => k z) (((schemeComplexPointsFunctor.map_comp _ _).symm.trans
    (congrArg schemeComplexPointsFunctor.map h.symm)).trans (schemeComplexPointsFunctor.map_comp _ _))

variable [LocallyPathConnectedSpace (X f V)] [StronglyLocallyContractibleSpace (X f V)]
  [MetrizableSpace (X f V)] [LocallyPathConnectedSpace (Y f a V)]
  [StronglyLocallyContractibleSpace (Y f a V)] [MetrizableSpace (Y f a V)]
  (I : InjectiveResolution (constantRationalSheaf (X f V)))
  (J : InjectiveResolution (constantRationalSheaf (Y f a V)))

abbrev projectiveTestFamilyFourthPullback := (DerivedCategory.Plus.homologyFunctor (RationalSheaves (Op V)) 4).map
  (familyRestrictedDerivedPullback (map a) (w f a) V I J)

/-- A zero restriction under the actual test stalk map implies zero
Betti pullback to the corresponding scalar scheme fibre. -/
theorem projectiveTestFamily_fibrePullback_eq_zero_of_stalk
    {F : Variety} (e : F.toOver ≅ actualComplexFibre f t.val)
    (x : directImageStalk (f₀ f V) 4 t)
    (hx : (rationalStalkFunctor t).map (projectiveTestFamilyFourthPullback f a V I J) x = 0) :
    schemeBettiMap Q 4 (complexFibreMap f t.val a ≫ e.inv)
      (pb (map e.hom ≫ (scalarTopIso f V t).hom) 4
        (derivedStalkToFiberBetti (f₀ f V) I 4 t x)) = 0 := by
  let A := (scalarTopIso f V t).hom
  let C := (scalarTopIso (g f a) V t).hom
  let m := complexFibreMap f t.val a
  let β := familyFibreMap (q f a V) (hq f a V) t
  let y := derivedStalkToFiberBetti (f₀ f V) I 4 t x
  have hz := ConcreteCategory.congr_hom
    (familyDerivedPullback_restrict_fibre (X := X f V) (Y := Y f a V)
      (S := Op V) (f := f₀ f V) (g := g₀ f a V) (q f a V) (hq f a V) I J t) x
  change derivedStalkToFiberBetti (g₀ f a V) J 4 t
    ((rationalStalkFunctor t).map (projectiveTestFamilyFourthPullback f a V I J) x) =
    pb β 4 y at hz
  rw [hx, map_zero] at hz
  have hComp : map (m ≫ e.inv) ≫ (map e.hom ≫ A) = C ≫ β := by
    have he : (m ≫ e.inv) ≫ e.hom = m := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    calc
      map (m ≫ e.inv) ≫ (map e.hom ≫ A) = map ((m ≫ e.inv) ≫ e.hom) ≫ A :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun u => u ≫ A) (schemeComplexPointsFunctor.map_comp _ _).symm)
      _ = map m ≫ A := congrArg (fun u => map u ≫ A) he
      _ = C ≫ β := (scalarFibreHomeomorph_naturality f a V t).symm
  change pb (map (m ≫ e.inv)) 4 (pb (map e.hom ≫ A) 4 y) = 0
  have h1 := ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q
    (map (m ≫ e.inv)) (map e.hom ≫ A) 4) y
  have h2 := ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q C β 4) y
  change pb (map (m ≫ e.inv) ≫ (map e.hom ≫ A)) 4 y = _ at h1
  rw [hComp] at h1
  exact h1.symm.trans (h2.trans (by change pb C 4 (pb β 4 y) = 0; rw [← hz,map_zero]))

#print axioms projectiveTestFamily_fibrePullback_eq_zero_of_stalk

end
end MumfordUpstream.PrincipalCurveFibre
