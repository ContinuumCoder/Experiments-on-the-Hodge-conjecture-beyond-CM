import MumfordUpstream.AlgebraicFirstFiltrationRepresentatives
import MumfordUpstream.CyclicPeriodGenericDifferentialSections

/-! Every class in the original degree-one algebraic filtration of a
compact period curve has compatible regular representatives on its two charts. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Opposite Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.AlgebraicFirstFiltrationRepresentatives
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "X" => compactPeriodOver b p hp
local notation "T" => algebraicTruncationComplexInt X 1

/-- The comparison uses precisely the degree-one representative of the
original algebraic class and its two regular chart restrictions. -/
theorem periodAlgebraicFilteredH1_has_meromorphicChartRepresentatives
    (a : Algebraic.Sheaves.algebraicDeRham X 1)
    (ha : a ∈ OAI.NumberTheory.PadicHodge.GeometricComparison.FilteredComplexAdapter.FormsAdapter.filtration66 X 1 1) :
    let F := periodFiniteChart b p hp
    let M := Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 1
    letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
    ∃ (u : Algebraic.Sheaves.constantComplexSheaf X ⟶ (T).X 1) (hu : u ≫ (T).d 1 2 = 0),
      algebraicTruncationClass X 1 1 ((firstTruncationClosedMap X u hu).map DerivedCategory.Q) = a ∧
      ∃ (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ]),
        (∀ i, M.presheaf.map (homOfLE (le_top : F.firstDifferentialOpen i ≤ ⊤)).op
          (exteriorSectionOfFirstTruncation X u) = F.localFormPair ω η i) ∧
        kaehlerChartPullback F.generic ω = kaehlerChartPullback (reciprocalOpenToField b p) η := by
  obtain ⟨u,hu,he⟩ := algebraicFilteredH1_has_closedRepresentative X a ha
  exact ⟨u,hu,he,
    periodGlobalOneForm_has_common_meromorphicRepresentative b p hp (exteriorSectionOfFirstTruncation X u)⟩

#print axioms periodAlgebraicFilteredH1_has_meromorphicChartRepresentatives

end

end MumfordUpstream.CyclicPeriodCompactCurve
