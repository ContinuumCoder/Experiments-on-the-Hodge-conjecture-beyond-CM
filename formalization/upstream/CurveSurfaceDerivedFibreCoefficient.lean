import MumfordUpstream.CurveSurfaceDerivedPresheafModel
import MumfordUpstream.CurveSurfacePresheafNormalization
import MumfordUpstream.CurveSurfaceBettiFibreCoefficient

/-! On actual fibres the derived degree-four coefficient map of the
surface correspondence is its native Betti pullback, cup, and trace. -/

namespace MumfordUpstream.CurveSurfaceDerivedFibreCoefficient

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.FiberBettiStalk
open MumfordUpstream.CurveFamilyDerivedAction MumfordUpstream.CurveSurfaceBettiPresheaf
open MumfordUpstream.CurveSurfaceDerivedPresheafModel MumfordUpstream.CurveSurfacePresheafNormalization
open MumfordUpstream.CurveSurfacePresheafComplex
open MumfordUpstream.FiniteCoverCochainTrace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private abbrev H (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 4
private abbrev Sh (S : TopCat.{0}) := presheafToSheaf (Opens.grothendieckTopology S) R
private abbrev T {S : TopCat.{0}} (s : S) := stalkFunctor R s
private abbrev ST {S : TopCat.{0}} (s : S) := TopCat.Sheaf.forget R S ⋙ T s

private def stalkSheafification {S : TopCat.{0}} (s : S) : T s ≅ Sh S ⋙ ST s :=
  NatIso.ofComponents (fun P => @asIso _ _ _ _ ((T s).map (toSheafify (Opens.grothendieckTopology S) P))
    (stalkFunctor_map_unit_toSheafify_isIso (X := S) s R P)) (fun {P Q} a => by
      change (T s).map a ≫ (T s).map (toSheafify (Opens.grothendieckTopology S) Q) =
        (T s).map (toSheafify (Opens.grothendieckTopology S) P) ≫
          (T s).map (sheafifyMap (Opens.grothendieckTopology S) a)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (T s).map (toSheafify_naturality (Opens.grothendieckTopology S) a))

variable {X S : TopCat.{0}} (f : X ⟶ S)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (I : InjectiveResolution (constantRationalSheaf X))

/-- The derived target coefficient sheaf, in the original Betti
normalization on every inverse image of a parameter open. -/
def targetBettiSheafIso : (H S).obj (directImageConstant f) ≅ (Sh S).obj (fiberBettiPresheaf f 4) :=
  targetPresheafIso f I ≪≫ (Sh S).mapIso (targetBettiPresheafIso f)

/-- The shifted source coefficient sheaf, in ordinary degree zero. -/
def sourceBettiSheafIso : (H S).obj ((directImageConstant f)⟦(-4 : ℤ)⟧) ≅ (Sh S).obj (fiberBettiPresheaf f 0) :=
  sourcePresheafIso f I ≪≫ (Sh S).mapIso (sourceBettiPresheafIso f)

/-- The target stalk goes to the actual Betti cohomology of the fibre. -/
def targetToFibre (s : S) : (ST s).obj ((H S).obj (directImageConstant f)) ⟶
    Basic.singularCohomology Q (fiberSpace f s) 4 :=
  (ST s).map (targetBettiSheafIso f I).hom ≫ (stalkSheafification s).inv.app (fiberBettiPresheaf f 4) ≫
    stalkToFiberBetti f s 4

/-- The source stalk of the covering curve goes to its actual finite
fibre, in ordinary degree zero. -/
def sourceToFibre (s : S) : (ST s).obj ((H S).obj ((directImageConstant f)⟦(-4 : ℤ)⟧)) ⟶
    Basic.singularCohomology Q (fiberSpace f s) 0 :=
  (ST s).map (sourceBettiSheafIso f I).hom ≫ (stalkSheafification s).inv.app (fiberBettiPresheaf f 0) ≫
    stalkToFiberBetti f s 0

theorem targetToFibre_isIso (s : S)
    (hbasis : ∀ (V : Opens S), s ∈ V → ∃ (U : Opens S) (hs : s ∈ U),
      U ≤ V ∧ Nonempty (ProductChart f s U hs)) : IsIso (targetToFibre f I s) := by
  let : IsIso (stalkToFiberBetti f s 4) := stalkToFiberBetti_isIso f s 4 hbasis
  unfold targetToFibre
  infer_instance

theorem sourceToFibre_isIso (s : S)
    (hbasis : ∀ (V : Opens S), s ∈ V → ∃ (U : Opens S) (hs : s ∈ U),
      U ≤ V ∧ Nonempty (ProductChart f s U hs)) : IsIso (sourceToFibre f I s) := by
  let : IsIso (stalkToFiberBetti f s 0) := stalkToFiberBetti_isIso f s 0 hbasis
  unfold sourceToFibre
  infer_instance

/-- Surjectivity in degree zero only requires a retraction of a
neighborhood of the actual fibre. -/
theorem sourceToFibre_surjective_of_stalk_surjective (s : S)
    (h : Function.Surjective (stalkToFiberBetti f s 0)) : Function.Surjective (sourceToFibre f I s) := by
  let u := (ST s).map (sourceBettiSheafIso f I).hom ≫
    (stalkSheafification s).inv.app (fiberBettiPresheaf f 0)
  let : IsIso u := inferInstanceAs (IsIso (((ST s).mapIso (sourceBettiSheafIso f I)).hom ≫
    ((stalkSheafification s).app (fiberBettiPresheaf f 0)).inv))
  exact h.comp (ConcreteCategory.bijective_of_isIso u).2

variable {E C : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f) (γ : cochainCocycles (K E) 4)
  [LocallyPathConnectedSpace C] [StronglyLocallyContractibleSpace C] [MetrizableSpace C]
  (J : InjectiveResolution (constantRationalSheaf C))

private theorem surfaceClosed : (K E).d 4 5 γ.val = 0 := (mem_cochainCocycles_iff _ _ _).mp γ.property

/-- The actual higher direct-image map is the sheafification of the
ordinary local Betti surface map. -/
theorem actionDerived_bettiSheaf :
    (H S).map (actionDerived P f q g h γ.val (surfaceClosed γ) J I) ≫ (targetBettiSheafIso f I).hom =
      (sourceBettiSheafIso g J).hom ≫ (Sh S).map (surfaceBettiPresheafAction P f q g h γ 0) := by
  let u := actionDerived P f q g h γ.val (surfaceClosed γ) J I
  let M := presheafShiftedAction P f q g h γ.val (surfaceClosed γ)
  let A := targetBettiPresheafIso f
  let B := sourceBettiPresheafIso g
  let η := surfaceBettiPresheafAction P f q g h γ 0
  have h₀ := actionDerived_presheafModel f I P q g h γ.val (surfaceClosed γ) J
  have h₁ : homologyMap M 4 ≫ A.hom = B.hom ≫ η := presheafShiftedAction_degreeFour f P q g h γ
  change (H S).map u ≫ (targetPresheafIso f I).hom ≫ (Sh S).map A.hom =
    ((sourcePresheafIso g J).hom ≫ (Sh S).map B.hom) ≫ (Sh S).map η
  rw [reassoc_of% h₀, ← (Sh S).map_comp, h₁, (Sh S).map_comp, Category.assoc]

/-- In the native degree-four direct image, the coefficient of a chosen
finite sheet is computed by the true fibre's cup-and-trace operation. -/
theorem actionDerived_restrict_fibre (s : S) :
    (ST s).map ((H S).map (actionDerived P f q g h γ.val (surfaceClosed γ) J I)) ≫ targetToFibre f I s =
      sourceToFibre g J s ≫ surfaceBettiFibreAction P f q g h s (cochainClass _ 4 γ) 0 := by
  let d := (H S).map (actionDerived P f q g h γ.val (surfaceClosed γ) J I)
  let a := (sourceBettiSheafIso g J).hom
  let b := (targetBettiSheafIso f I).hom
  let η := surfaceBettiPresheafAction P f q g h γ 0
  let B := stalkSheafification s
  let u := stalkToFiberBetti f s 4
  let v := stalkToFiberBetti g s 0
  let F := surfaceBettiFibreAction P f q g h s (cochainClass _ 4 γ) 0
  have h₀ : d ≫ b = a ≫ (Sh S).map η := actionDerived_bettiSheaf f I P q g h γ J
  have h₁ : (ST s).map ((Sh S).map η) ≫ B.inv.app (fiberBettiPresheaf f 4) =
    B.inv.app (fiberBettiPresheaf g 0) ≫ (T s).map η := B.inv.naturality η
  have h₂ : (T s).map η ≫ u = v ≫ F := surfaceBettiStalk_restrict_fibre P f q g h s γ 0
  change (ST s).map d ≫ (ST s).map b ≫ B.inv.app (fiberBettiPresheaf f 4) ≫ u =
    ((ST s).map a ≫ B.inv.app (fiberBettiPresheaf g 0) ≫ v) ≫ F
  rw [← (ST s).map_comp_assoc, h₀, (ST s).map_comp, Category.assoc, Category.assoc]
  apply congrArg (fun v => (ST s).map a ≫ v)
  let Bx := B.inv.app (fiberBettiPresheaf f 4)
  let Bc := B.inv.app (fiberBettiPresheaf g 0)
  calc
    _ = ((ST s).map ((Sh S).map η) ≫ Bx) ≫ u := (Category.assoc _ _ _).symm
    _ = (Bc ≫ (T s).map η) ≫ u := congrArg (fun t => t ≫ u) h₁
    _ = Bc ≫ ((T s).map η ≫ u) := Category.assoc _ _ _
    _ = Bc ≫ (v ≫ F) := congrArg (fun t => Bc ≫ t) h₂
    _ = _ := (Category.assoc _ _ _).symm

#print axioms actionDerived_bettiSheaf
#print axioms actionDerived_restrict_fibre
#print axioms sourceToFibre_isIso
#print axioms targetToFibre_isIso

end
end MumfordUpstream.CurveSurfaceDerivedFibreCoefficient
