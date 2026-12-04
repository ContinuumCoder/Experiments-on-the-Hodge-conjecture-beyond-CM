import MumfordUpstream.CyclicPeriodGlobalDifferential

/-! The five opposite eigendifferentials on each proper cyclic period curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- The five regular opposite differentials on the actual finite chart of either cover. -/
def finitePeriodOppositeForm (b : CoverType) (j : Fin 5) : Ω[(periodFiniteChart b p hp).algebra⁄ℂ] := by
  cases b
  · exact gaussianFiniteOppositeForm p hp j
  · exact eisensteinFiniteOppositeForm p hp j

theorem finitePeriodOppositeForm_toField (b : CoverType) (j : Fin 5)
    [Fact (Irreducible (coverPolynomial b p))] :
    kaehlerChartPullback (periodFiniteChart b p hp).generic (finitePeriodOppositeForm p hp b j) =
      oppositeDifferential b p j := by
  cases b
  · exact gaussianFiniteOppositeForm_toField p hp j
  · exact eisensteinFiniteOppositeForm_toField p hp j

/-- The Kähler representatives of the opposite differentials on the finite and reciprocal ranges. -/
def periodLocalOppositeDifferential (b : CoverType) (j : Fin 5) (i : Bool) :
    Ω[(periodFiniteChart b p hp).sectionAlgebra i⁄ℂ] :=
  (periodFiniteChart b p hp).localDifferentialPair
    (finitePeriodOppositeForm p hp b j) (reciprocalOppositeForm b p j) i

theorem periodLocalOppositeDifferentials_agree (b : CoverType) (j : Fin 5) :
    let F := periodFiniteChart b p hp
    kaehlerChartPullback (F.sectionRestriction false).hom (periodLocalOppositeDifferential p hp b j false) =
      kaehlerChartPullback (F.sectionRestriction true).hom (periodLocalOppositeDifferential p hp b j true) := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  exact (periodFiniteChart b p hp).localDifferentialPair_agree _ _
    ((finitePeriodOppositeForm_toField p hp b j).trans (reciprocalOppositeForm_toField b p j).symm)

/-- Each of the paper's opposite period differentials is a global algebraic one-form on either compact normalization. -/
theorem periodGlobalOppositeForm_exists (b : CoverType) (j : Fin 5) :
    let F := periodFiniteChart b p hp
    let Y := compactPeriodCurve b p hp
    ∃ s : Line.Bundles.structureModule Y ⟶
        Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1,
      ∀ i, s.app (F.firstDifferentialOpen i) (1 : Γ(Y, F.firstDifferentialOpen i)) =
        F.localFormPair (finitePeriodOppositeForm p hp b j) (reciprocalOppositeForm b p j) i := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  exact (periodFiniteChart b p hp).globalDifferentialPair_exists _ _
    ((finitePeriodOppositeForm_toField p hp b j).trans (reciprocalOppositeForm_toField b p j).symm)

#print axioms periodLocalOppositeDifferentials_agree
#print axioms periodGlobalOppositeForm_exists

end

end MumfordUpstream.CyclicPeriodCompactCurve
