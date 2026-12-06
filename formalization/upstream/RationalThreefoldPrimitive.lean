import MumfordUpstream.RationalThreefoldHodgeFour
import MumfordUpstream.ProjectivePureThreeOnePrimitive

/-! A closed (3,1) form on a rational smooth projective threefold is
the derivative of an actual smooth (3,0) form. -/

namespace MumfordUpstream.RationalThreefoldPrimitive

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open MumfordUpstream.AffineNativeForms MumfordUpstream.ProjectiveRatioField
open MumfordUpstream.RationalThreefoldHodgeFour
open MumfordUpstream.ProjectivePureThreeOnePrimitive

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem exists_purePrimitive (X : IntegralProjectiveVariety)
    (hdim : X.complexDimension = 3)
    (g : affineOver (RatField (Fin 3)) ⟶ X.toOver)
    (hg : g.left (IsLocalRing.closedPoint (RatField (Fin 3))) = genericPoint X.toOver.left)
    [IsIso (Scheme.stalkClosedPointTo g.left)]
    (f : X.presentation.componentClosedForms 4)
    (hf : f.val ∈ X.presentation.componentPureForms 3 1) :
    ∃ b : X.presentation.componentPureForms 3 0,
      X.presentation.componentExteriorDerivative 3 b.val = f.val := by
  let P := X.presentation
  let : ∀ c : irreducibleComponents P.carrier, MeasurableSpace (P.componentVariety c).analyticSpace :=
    fun _ => borel _
  let : ∀ c : irreducibleComponents P.carrier, BorelSpace (P.componentVariety c).analyticSpace :=
    fun _ => ⟨rfl⟩
  have hF : P.closedFormBettiClass 4 f ∈ Target.projectiveBettiHodgeFiltration P 4 3 := by
    rw [Projective.Filtration.projectiveBettiHodgeFiltration_eq_closedSmoothFiltration]
    refine ⟨f, ?_, rfl⟩
    change f.val ∈ filteredForms P 4 3
    exact Submodule.mem_iSup_of_mem (⟨(3,1),rfl⟩ : Bidegree 4)
      (Submodule.mem_iSup_of_mem (le_rfl : (3 : ℤ) ≤ 3) hf)
  rw [rationalThreefold_fourthHodgeFiltration_three_eq_bot X hdim g hg] at hF
  exact exists_pureThreeZero_primitive P f hf ((Submodule.mem_bot ℂ).mp hF)

#print axioms exists_purePrimitive

end
end MumfordUpstream.RationalThreefoldPrimitive
