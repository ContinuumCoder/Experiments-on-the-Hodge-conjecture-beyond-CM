import MumfordUpstream.CurveSurfaceActionCocycles
import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular

/-! # Ordinary restriction of the finite-cover surface action -/

namespace MumfordUpstream.CurveSurfaceActionOpenClasses

open CategoryTheory TopologicalSpace
open MumfordUpstream.CurveFamilyCochainAction MumfordUpstream.CurveSurfaceActionCocycles
open MumfordUpstream.FiniteCoverCochainTrace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev pull := @Functor.singularCohomologyPullback ℚ _ Q

variable {E X C S : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (f : X ⟶ S) (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f) (U : Opens S)

private abbrev XU := (Opens.map f).obj U
private abbrev CU := (Opens.map g).obj U
private abbrev EU := (Opens.map p).obj (XU f U)

/-- The Betti operation on any actual preimage open is the restriction
of the original ordinary cup-and-finite-trace action. -/
theorem surfaceActionCocycle_class_restrict (γ : cochainCocycles (K E) 4) (n : ℕ)
    (a₀ : (K C).homology n) (a : cochainCocycles (K (TopCat.of (CU g U))) n)
    (ha : cochainClass _ n a = pull (CU g U).inclusion' n a₀) :
    cochainClass _ (4+n) (surfaceActionCocycle P f q g h U γ n a) =
      pull (XU f U).inclusion' (4+n) (HomologicalComplex.homologyMap (trace P) (4+n)
        (singularCohomologyCup E 4 n (cochainClass (K E) 4 γ) (pull q n a₀))) := by
  let W := EU (p := p) f U
  let j := W.inclusion'
  let j' := (CU g U).inclusion'
  let qU := sheetToCurveOpen f q g h U
  have hc : qU ≫ j' = j ≫ q := by
    apply TopCat.ext
    intro _
    rfl
  have hp : pull qU n (pull j' n a₀) = pull j n (pull q n a₀) := by
    have t := (Functor.singularCohomologyPullback_comp Q qU j' n).symm.trans
      ((congrArg (fun v => pull v n) hc).trans (Functor.singularCohomologyPullback_comp Q j q n))
    exact ConcreteCategory.congr_hom t a₀
  have ht := congrArg (fun v => HomologicalComplex.homologyMap v (4+n)) (trace_restrict P (XU f U))
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at ht
  have he := ConcreteCategory.congr_hom ht (singularCohomologyCup E 4 n
    (cochainClass (K E) 4 γ) (pull q n a₀))
  change pull (XU f U).inclusion' (4+n) (HomologicalComplex.homologyMap (trace P) (4+n) _) =
    HomologicalComplex.homologyMap (trace (restrictCover P (XU f U))) (4+n) (pull j (4+n) _) at he
  rw [surfaceActionCocycle_class, ha, hp, he]
  rw [OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback]
  rfl

#print axioms surfaceActionCocycle_class_restrict

end

end MumfordUpstream.CurveSurfaceActionOpenClasses
