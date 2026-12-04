import MumfordUpstream.CyclicPeriodUnbranchedDeckRestriction
import MumfordUpstream.CyclicPeriodCompactAnalytic

/-! The compact Betti deck map restricts to actual pullback along the
same scalar deck transformation on the affine unbranched curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

abbrev compactPeriodUnbranchedOver :
    affineSchemeOver ℂ (UnbranchedCoverRing b p) ⟶ compactPeriodOver b p hp :=
  compactPeriodUnbranchedOpenOver b p hp

def unbranchedDeckOver (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    affineSchemeOver ℂ (UnbranchedCoverRing b p) ⟶ affineSchemeOver ℂ (UnbranchedCoverRing b p) :=
  affineAlgHomOverSpecEquiv ℂ (UnbranchedCoverRing b p) (UnbranchedCoverRing b p)
    ((unbranchedDeck b p ζ hζ).restrictScalars ℂ)

theorem compactPeriodDeckOver_restricts_unbranched (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    compactPeriodUnbranchedOver b p hp ≫ (compactPeriodDeckOver b p hp ζ hζ).hom =
      unbranchedDeckOver b p ζ hζ ≫ compactPeriodUnbranchedOver b p hp := by
  apply Over.OverMorphism.ext
  exact compactPeriodDeck_restricts_unbranched b p hp ζ hζ

private theorem schemeBettiMap_comp_native {R : Type} [Ring R] (M : ModuleCat R) (n : ℕ)
    {X Y Z : Over (Spec (.of ℂ))} (f : X ⟶ Y) (g : Y ⟶ Z) :
    schemeBettiMap M n (f ≫ g) = schemeBettiMap M n g ≫ schemeBettiMap M n f := by
  unfold schemeBettiMap
  rw [Functor.map_comp,OAI.AlgebraicTopology.Cohomology.Singular.Functor.singularCohomologyPullback_comp]

/-- Naturality holds on the genuine singular cohomology of complex
scheme points, with any native coefficient module. -/
theorem compactPeriodDeck_BettiRestriction_natural {R : Type} [Ring R] (M : ModuleCat R) (n : ℕ)
    (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    schemeBettiMap M n (compactPeriodDeckOver b p hp ζ hζ).hom ≫
        schemeBettiMap M n (compactPeriodUnbranchedOver b p hp) =
      schemeBettiMap M n (compactPeriodUnbranchedOver b p hp) ≫
        schemeBettiMap M n (unbranchedDeckOver b p ζ hζ) := by
  rw [← schemeBettiMap_comp_native,← schemeBettiMap_comp_native,compactPeriodDeckOver_restricts_unbranched]

theorem compactPeriodBettiH1Deck_restricts_unbranched (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    (compactPeriodBettiH1Deck b p hp ζ hζ).hom ≫
        schemeBettiMap (ModuleCat.of ℂ ℂ) 1 (compactPeriodUnbranchedOver b p hp) =
      schemeBettiMap (ModuleCat.of ℂ ℂ) 1 (compactPeriodUnbranchedOver b p hp) ≫
        schemeBettiMap (ModuleCat.of ℂ ℂ) 1 (unbranchedDeckOver b p ζ hζ) :=
  by rw [compactPeriodBettiH1Deck_hom,compactPeriodDeck_BettiRestriction_natural]

#print axioms compactPeriodDeckOver_restricts_unbranched
#print axioms compactPeriodDeck_BettiRestriction_natural
#print axioms compactPeriodBettiH1Deck_restricts_unbranched

end

end MumfordUpstream.CyclicPeriodCompactCurve
