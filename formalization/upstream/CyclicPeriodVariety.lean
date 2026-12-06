import MumfordUpstream.CyclicEisensteinSmoothProjective
import OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective

/-! The smooth projective varieties underlying the cyclic period curves. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory AlgebraicGeometry Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry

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

#print axioms compactPeriodVariety_toOver

end

end MumfordUpstream.CyclicPeriodCompactCurve
