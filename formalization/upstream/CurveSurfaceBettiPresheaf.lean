import MumfordUpstream.CurveSurfaceActionCocycles
import MumfordUpstream.SurfaceShiftedCocycleClass
import MumfordUpstream.FiberBettiStalk

/-! Over every parameter open, the coefficient map is the same native
surface cup and finite-cover trace. -/

namespace MumfordUpstream.CurveSurfaceBettiPresheaf

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open Mumford.FiberBettiStalk
open MumfordUpstream.CurveFamilyCochainAction MumfordUpstream.CurveSurfaceActionCocycles
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.SurfaceCochainShift
open MumfordUpstream.SurfaceShiftedCocycleClass
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev R := ModuleCat.{0} ℚ
private abbrev K := Basic.singularCochains Q
private abbrev e := ComplexShape.embeddingUpNat
private abbrev O {A S : TopCat.{0}} (f : A ⟶ S) (U : Opens S) := TopCat.of ((Opens.map f).obj U)
private abbrev σ (L : CochainComplex R ℕ) (n : ℕ) :=
  ((HomologicalComplex.homologyFunctor R (.up ℤ) 0).shiftIso (-4 : ℤ) ((4+n : ℕ) : ℤ) (n : ℤ)
    (by omega)).app (L.extend e)

variable {E X C S : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (f : X ⟶ S) (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f) (γ : cochainCocycles (K E) 4)

private theorem γ_closed : (K E).d 4 5 γ.val = 0 := (mem_cochainCocycles_iff _ _ _).mp γ.property

/-- The actual degree-raising operator on ordinary Betti groups on an
open of the original parameter. -/
def surfaceBettiOpenAction (U : Opens S) (n : ℕ) :
    Basic.singularCohomology Q (O g U) n ⟶ Basic.singularCohomology Q (O f U) (4+n) :=
  ((K (O g U)).extendHomologyIso e (rfl : e.f n = (n : ℤ))).inv ≫ (σ (K (O g U)) n).inv ≫
    homologyMap (shiftedMap (K (O g U)) (K (O f U)) (actionDegree P f q g h γ.val U)
      (actionDegree_d P f q g h γ.val (γ_closed γ) U)) ((4+n : ℕ) : ℤ) ≫
    ((K (O f U)).extendHomologyIso e (rfl : e.f (4+n) = ((4+n : ℕ) : ℤ))).hom

/-- The comparison carries classes of actual cocycles to classes of the
original cochain operation in every degree. -/
theorem surfaceBettiOpenAction_cochainClass (U : Opens S) (n : ℕ)
    (a : cochainCocycles (K (O g U)) n) :
    surfaceBettiOpenAction P f q g h γ U n (cochainClass _ n a) =
      cochainClass _ (4+n) (surfaceActionCocycle P f q g h U γ n a) :=
  shiftedMap_cochainClass (actionDegree P f q g h γ.val U)
    (actionDegree_d P f q g h γ.val (γ_closed γ) U) n a
    (surfaceActionCocycle P f q g h U γ n a)
    (surfaceActionCocycle_val P f q g h U γ n a).symm

private abbrev incl {A S : TopCat.{0}} (f : A ⟶ S) {U V : Opens S} (r : U ⟶ V) :=
  (Opens.toTopCat A).map ((Opens.map f).map r)

/-- The open cohomology operations assemble into a morphism of actual
Betti restriction presheaves. -/
def surfaceBettiPresheafAction (n : ℕ) : fiberBettiPresheaf g n ⟶ fiberBettiPresheaf f (4+n) where
  app U := surfaceBettiOpenAction P f q g h γ U.unop n
  naturality U V r := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a,ha⟩ := cochainClass_surjective (K (O g U.unop)) n x
    have ht : surfaceActionCocycle P f q g h V.unop γ n
        (cochainCocycleMap (Functor.singularPullback Q (incl g r.unop)) n a) =
        cochainCocycleMap (Functor.singularPullback Q (incl f r.unop)) (4+n)
          (surfaceActionCocycle P f q g h U.unop γ n a) := by
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (actionDegree_natural P f q g h γ.val r.unop n) a.val
    change surfaceBettiOpenAction P f q g h γ V.unop n
        (homologyMap (Functor.singularPullback Q (incl g r.unop)) n x) =
      homologyMap (Functor.singularPullback Q (incl f r.unop)) (4+n)
        (surfaceBettiOpenAction P f q g h γ U.unop n x)
    let G := Functor.singularPullback Q (incl g r.unop)
    let F := Functor.singularPullback Q (incl f r.unop)
    have hg := cochainClass_naturality G n a
    have hf := cochainClass_naturality F (4+n) (surfaceActionCocycle P f q g h U.unop γ n a)
    rw [← ha]
    calc
      _ = surfaceBettiOpenAction P f q g h γ V.unop n
          (cochainClass _ n (cochainCocycleMap G n a)) :=
        congrArg (surfaceBettiOpenAction P f q g h γ V.unop n) hg
      _ = cochainClass _ (4+n)
          (surfaceActionCocycle P f q g h V.unop γ n (cochainCocycleMap G n a)) :=
        surfaceBettiOpenAction_cochainClass P f q g h γ V.unop n _
      _ = cochainClass _ (4+n) (cochainCocycleMap F (4+n)
          (surfaceActionCocycle P f q g h U.unop γ n a)) := congrArg (cochainClass _ (4+n)) ht
      _ = homologyMap F (4+n)
          (cochainClass _ (4+n) (surfaceActionCocycle P f q g h U.unop γ n a)) := hf.symm
      _ = _ := congrArg (homologyMap F (4+n))
        (surfaceBettiOpenAction_cochainClass P f q g h γ U.unop n a).symm

#print axioms surfaceBettiPresheafAction

end
end MumfordUpstream.CurveSurfaceBettiPresheaf
