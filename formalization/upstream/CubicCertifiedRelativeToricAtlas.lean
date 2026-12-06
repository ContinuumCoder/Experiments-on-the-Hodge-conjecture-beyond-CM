import MumfordUpstream.CubicRelativeToricChartAlgebra

/-! Algebraic factorization and relative étale coordinates for the certified toric charts. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option maxHeartbeats 2800000

/-- On each of the 29 monomial charts, the equation factors over the
base ring itself. The strict factor and all toric boundary equations
through a point over the center are simultaneously relative étale coordinates. -/
theorem exists_certifiedRelativeToricAtlas (j : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial CertifiedFrameRing, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      let F := X NewtonVariable.z ^ 2 + rename branchToNewton (branchCorrection D (certifiedRelativeFramedBranch j))
      ∀ a : Fin 29,
        let P := relativeStrictPolynomial a F
        relativeToricMap a F = relativeToricExceptionalMonomial a * P ∧
        (∀ (q : CertifiedCubicPlaneParameter) (y : Fin 5 → ℂ),
          monomialMap a y = 0 → eval y (P.map (certifiedFrameEval q)) = 0 →
          RelativeEtaleBoundaryCoordinates (certifiedFrameEval q) y P ∧
            ∃ i : Fin 5, y i ≠ 0 ∧ eval y (pderiv i (P.map (certifiedFrameEval q))) ≠ 0) ∧
        ∀ i ∈ chartExceptionalAxes a, ∀ q : CertifiedCubicPlaneParameter,
          ¬ (X i : MvPolynomial (Fin 5) ℂ) ∣ P.map (certifiedFrameEval q) := by
  obtain ⟨D,hD₃,hD,hChart⟩ := exists_certifiedRelativeToricCorrection j
  refine ⟨D,hD₃,hD,?_⟩
  dsimp only
  intro a
  refine ⟨?_,?_,?_⟩
  · apply certifiedPolynomial_eq_of_specializations
    intro q
    apply MvPolynomial.funext
    intro y
    rw [eval_map_relativeToricMap,map_mul,map_mul,relativeStrictPolynomial_map]
    have hm : eval y ((relativeToricExceptionalMonomial a : MvPolynomial (Fin 5) CertifiedFrameRing).map
        (certifiedFrameEval q)) = extractMonomial a y := by
      simp [relativeToricExceptionalMonomial,extractMonomial]
    rw [hm]
    exact (hChart q a y).1
  · intro q y hY hP
    rw [relativeStrictPolynomial_map] at hP
    obtain ⟨i,hi,hDerivative⟩ := (hChart q a y).2.1 hY hP
    have hDerivative' : eval y (pderiv i ((relativeStrictPolynomial a (X NewtonVariable.z ^ 2 +
        rename branchToNewton (branchCorrection D (certifiedRelativeFramedBranch j)))).map (certifiedFrameEval q))) ≠ 0 := by
      rw [relativeStrictPolynomial_map]
      exact hDerivative
    exact ⟨relativeEtaleBoundaryCoordinates_of_specialized_transverse _ _ _ i hi hDerivative',i,hi,hDerivative'⟩
  · intro i hi q
    rw [relativeStrictPolynomial_map]
    exact (hChart q a 0).2.2 i hi

#print axioms exists_certifiedRelativeToricAtlas

end
end MumfordUpstream.CubicAmbientTopology
