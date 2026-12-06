import MumfordUpstream.ProjectiveTwistedDegreeOne

/-! Acyclicity of the image of the twisted differential, for the
ordinary differential on smooth forms of a projective complex scheme. -/

namespace MumfordUpstream.ProjectiveClosedRotationCodifferential

open OAI
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicClasses.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1200
set_option maxHeartbeats 2800000

variable (X : SmoothProjectivePresentation)
  [∀ c : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety c).analyticSpace]
  [∀ c : irreducibleComponents X.carrier, BorelSpace (X.componentVariety c).analyticSpace]

private theorem derivative_class_zero (n : ℕ) (u : X.componentForms n) :
    X.closedFormBettiClass (n+1)
      ⟨X.componentExteriorDerivative n u, X.componentExteriorDerivative_squared n u⟩ = 0 := by
  rw [← map_zero (X.closedFormBettiClass (n+1))]
  apply (closedFormBettiClass_eq_iff_exact X (n+1) _ _).mpr
  change X.componentExteriorDerivative n u - 0 ∈ X.componentExactForms (n+1)
  rw [sub_zero, X.mem_componentExactForms_iff]
  intro c
  exact ⟨u c, rfl⟩

theorem twistedExact_ordinaryClosed_degreeOne_zero
    (v : X.componentForms 0)
    (hv : X.componentExteriorDerivative 1 (componentTwistedDerivative X 0 v) = 0) :
    componentTwistedDerivative X 0 v = 0 := by
  let v₀ := (componentQuarterTurn X 0).symm v
  have h0 : componentQuarterTurn X 0 v₀ = v := (componentQuarterTurn X 0).apply_symm_apply v
  let a : X.componentClosedForms 1 :=
    ⟨X.componentExteriorDerivative 0 v₀, X.componentExteriorDerivative_squared 0 v₀⟩
  have h1 : componentQuarterTurn X 1 a.val = componentTwistedDerivative X 0 v := by
    rw [← h0, componentTwistedDerivative_quarterTurn]
  have hTwist : componentTwistedDerivative X 1 a.val = 0 := by
    apply (componentQuarterTurn X 2).injective
    rw [componentQuarterTurn_twistedDerivative, h1, hv, map_zero, neg_zero]
  rw [← h1, ddcExact_degree_one_zero X a (derivative_class_zero X 0 v₀) hTwist, map_zero]

theorem twistedExact_ordinaryClosed_exists_ddc (n : ℕ) (v : X.componentForms (n+1))
    (hv : X.componentExteriorDerivative (n+1+1) (componentTwistedDerivative X (n+1) v) = 0) :
    ∃ u : X.componentForms n,
      X.componentExteriorDerivative (n+1) (componentTwistedDerivative X n u) =
        componentTwistedDerivative X (n+1) v := by
  let v₀ := (componentQuarterTurn X (n+1)).symm v
  have h0 : componentQuarterTurn X (n+1) v₀ = v :=
    (componentQuarterTurn X (n+1)).apply_symm_apply v
  let a : X.componentClosedForms (n+1+1) :=
    ⟨X.componentExteriorDerivative (n+1) v₀, X.componentExteriorDerivative_squared (n+1) v₀⟩
  have h1 : componentQuarterTurn X (n+1+1) a.val = componentTwistedDerivative X (n+1) v := by
    rw [← h0, componentTwistedDerivative_quarterTurn]
  have hTwist : componentTwistedDerivative X (n+1+1) a.val = 0 := by
    apply (componentQuarterTurn X (n+1+1+1)).injective
    rw [componentQuarterTurn_twistedDerivative, h1, hv, map_zero, neg_zero]
  obtain ⟨w, hW⟩ := exists_ddcPrimitive X n a (derivative_class_zero X (n+1) v₀) hTwist
  refine ⟨componentQuarterTurn X n w, ?_⟩
  rw [← h1, ← hW,
    ← componentTwistedDerivative_quarterTurn X (n+1) (componentTwistedDerivative X n w),
    componentQuarterTurn_twistedDerivative, map_neg,
    componentTwistedDerivative_exterior_anticommute, neg_neg]

#print axioms twistedExact_ordinaryClosed_degreeOne_zero
#print axioms twistedExact_ordinaryClosed_exists_ddc

end
end MumfordUpstream.ProjectiveClosedRotationCodifferential
