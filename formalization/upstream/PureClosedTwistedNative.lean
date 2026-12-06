import MumfordUpstream.PureClosedTwistedExterior
import MumfordUpstream.ProjectiveTypeProjection

/-! The twisted exterior derivative vanishes on native closed pure forms. -/

namespace Mumford.Betti

open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.HodgeTheory.Decomposition.EuclideanForms.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.CovectorSymbolAction.Constructions
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.EuclideanMetric.CM.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200

def HasZeroTwistedDerivative (X : Variety) (n : ℕ)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace n) : Prop :=
  ∀ (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel), e ∈ atlas X.analyticModel X.analyticSpace →
    ∀ z ∈ varietyEuclideanDomain X e,
      twistedExteriorDerivative n (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)
        (euclideanChartForm X e n a.val) z = 0

theorem hasZeroTwistedDerivative_of_nativePure (X : Variety) (n : ℕ)
    (i : OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions.Bidegree n)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace n)
    (ha : a ∈ projectivePureForms X n i) (hd : SmoothManifoldForm.d a = 0) :
    HasZeroTwistedDerivative X n a := by
  rcases i with ⟨⟨p,q⟩,h⟩
  change p+q=n at h
  subst n
  have ha' : OAI.Analysis.DifferentialForms.Manifold.ManifoldBidegree.HasManifoldBidegree
      X.analyticModel X.analyticSpace p q a.val := by
    intro e he z hz
    exact (mem_projectivePureForms_chart X (p+q) ⟨(p,q),rfl⟩ a).mp ha e he z hz
  intro e he z hz
  exact twistedExteriorDerivative_eq_zero_of_pureClosed X p q e he a ha' hd hz

#print axioms hasZeroTwistedDerivative_of_nativePure

end
end Mumford.Betti
