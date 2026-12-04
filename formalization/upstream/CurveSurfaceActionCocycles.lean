import MumfordUpstream.CurveFamilyCochainAction

/-! # The cochain surface action gives the ordinary Betti action -/

namespace MumfordUpstream.CurveSurfaceActionCocycles

open CategoryTheory TopologicalSpace
open MumfordUpstream.CurveFamilyCochainAction MumfordUpstream.CurveFamilyCycleCochainCup
open MumfordUpstream.FiniteCoverCochainTrace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q

variable {E X C S : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (f : X ⟶ S) (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f) (U : Opens S)

private abbrev XU := (Opens.map f).obj U
private abbrev CU := (Opens.map g).obj U
private abbrev EU := (Opens.map p).obj (XU f U)

private abbrev j := (EU (p := p) f U).inclusion'
private abbrev qU := sheetToCurveOpen f q g h U
private abbrev P' := restrictCover P (XU f U)

private abbrev localCocycle (γ : cochainCocycles (K E) 4) :=
  cochainCocycleMap (Functor.singularPullback Q (j (p := p) f U)) 4 γ

/-- Apply the actual open cochain operation to a singular cocycle. -/
def surfaceActionCocycle (γ : cochainCocycles (K E) 4) (n : ℕ)
    (a : cochainCocycles (K (TopCat.of (CU g U))) n) :
    cochainCocycles (K (TopCat.of (XU f U))) (4+n) :=
  cochainCocycleMap (trace (P' P f U)) (4+n)
    (cocycleCupWith (TopCat.toSSet.obj (TopCat.of (EU (p := p) f U))) (LinearMap.mul ℚ ℚ) 4 n
      (localCocycle (p := p) f U γ)
      (cochainCocycleMap (Functor.singularPullback Q (qU f q g h U)) n a))

/-- Underlying cochains are exactly those used to define the derived action. -/
theorem surfaceActionCocycle_val (γ : cochainCocycles (K E) 4) (n : ℕ)
    (a : cochainCocycles (K (TopCat.of (CU g U))) n) :
    (surfaceActionCocycle P f q g h U γ n a).val = actionDegree P f q g h γ.val U n a.val := rfl

/-- The specified cochains give the ordinary class of the actual cup and
finite-cover trace in each preimage open. -/
theorem surfaceActionCocycle_class (γ : cochainCocycles (K E) 4) (n : ℕ)
    (a : cochainCocycles (K (TopCat.of (CU g U))) n) :
    cochainClass _ (4+n) (surfaceActionCocycle P f q g h U γ n a) =
      HomologicalComplex.homologyMap (trace (P' P f U)) (4+n)
        (singularCohomologyCup (TopCat.of (EU (p := p) f U)) 4 n
          (Functor.singularCohomologyPullback Q (j (p := p) f U) 4 (cochainClass (K E) 4 γ))
          (Functor.singularCohomologyPullback Q (qU f q g h U) n (cochainClass _ n a))) := by
  unfold surfaceActionCocycle
  rw [← cochainClass_naturality, cupSurface_class]
  simp only [localCocycle, Functor.singularCohomologyPullback, cochainClass_naturality]
  rfl

#print axioms surfaceActionCocycle_val
#print axioms surfaceActionCocycle_class

end

end MumfordUpstream.CurveSurfaceActionCocycles
