import MumfordUpstream.CyclicEisensteinSmoothProjective
import OAI.AlgebraicGeometry.Comparison.Betti.Projective.Filtration
import OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective

/-! The degree-one Hodge filtration of the actual period curves. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory AlgebraicGeometry Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions

noncomputable section

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

def compactPeriodSmoothProjectivePresentation :
    Foundations.Scheme.SmoothProjective.SmoothProjectivePresentation :=
  ⟨compactPeriodCurve b p hp, compactPeriodStructureMap b p hp,
    Classical.choice (compactPeriodProjectivePresentation_nonempty b p hp), by
      cases b
      · exact compactGaussianStructureMap_smooth p hp
      · exact compactEisensteinStructureMap_smooth p hp⟩

def compactPeriodVariety : Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety :=
  ⟨compactPeriodSmoothProjectivePresentation b p hp, compactPeriodCurve_isIntegral b p hp⟩

theorem compactPeriodVariety_toOver :
    (compactPeriodVariety b p hp).toOver = compactPeriodOver b p hp := rfl

private def bidegreeTen : Bidegree 1 := ⟨(1,0), rfl⟩

/-- The first filtered part of the native Betti group is its actual
holomorphic summand, for either of the smooth projective normalizations. -/
theorem compactPeriodBetti_F1_eq_holomorphic :
    Target.projectiveBettiHodgeFiltration (compactPeriodSmoothProjectivePresentation b p hp) 1 1 =
      hodgePiece (compactPeriodSmoothProjectivePresentation b p hp) 1 bidegreeTen := by
  rw [Projective.Filtration.projectiveBettiHodgeFiltration_eq_hodgeSum]
  let C := compactPeriodSmoothProjectivePresentation b p hp
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    have hd := i.property
    have he : i = bidegreeTen := by
      apply Subtype.ext
      apply Prod.ext
      · change i.val.1 = 1
        omega
      · change i.val.2 = 0
        omega
    rw [he]
  · exact le_iSup_of_le bidegreeTen
      (le_iSup_of_le (show (1 : ℤ) ≤ (bidegreeTen.val.1 : ℤ) from le_rfl) (le_rfl : hodgePiece C 1 bidegreeTen ≤ _))

#print axioms compactPeriodVariety_toOver
#print axioms compactPeriodBetti_F1_eq_holomorphic

end

end MumfordUpstream.CyclicPeriodCompactCurve
