import Mumford.CyclicEisensteinEquationPresentation
import MumfordUpstream.CyclicEisensteinBranchChart
import MumfordUpstream.CyclicGaussianSmoothProjective

/-! The actual Eisenstein normalization is a smooth projective curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry Mumford.Cubic Mumford.CyclicPeriodField Mumford.CyclicEisensteinAffineNormalization
open OAI.AlgebraicGeometry

noncomputable section

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

theorem compactEisensteinStructureMap_smooth :
    Smooth (compactPeriodStructureMap .eisenstein p hp) :=
  compactPeriodStructureMap_smooth_of_finiteChart .eisenstein p hp
    (compactEisensteinAffineOpen p hp) (compactEisensteinAffineOpen_isOpenImmersion p hp)
    (compactEisensteinAffineOpen_range p hp) (compactEisensteinAffineOpen_over_base p hp)
    (eisensteinAffineRing_smooth p hp)

/-- A smooth projective presentation for the actual Eisenstein curve and its complex structure map. -/
def compactEisensteinSmoothProjectivePresentation :
    Foundations.Scheme.SmoothProjective.SmoothProjectivePresentation :=
  ⟨compactPeriodCurve .eisenstein p hp, compactPeriodStructureMap .eisenstein p hp,
    Classical.choice (compactPeriodProjectivePresentation_nonempty .eisenstein p hp),
    compactEisensteinStructureMap_smooth p hp⟩

#print axioms compactEisensteinStructureMap_smooth
#print axioms compactEisensteinSmoothProjectivePresentation

end

end MumfordUpstream.CyclicPeriodCompactCurve
