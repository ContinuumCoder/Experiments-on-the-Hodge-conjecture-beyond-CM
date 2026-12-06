import MumfordUpstream.CubicRelativeBoundarySaturation
import OAI.AlgebraicGeometry.Resolution.Blowups.Affine.QuotientBaseChange

/-! The strict equation computes the exact scheme-theoretic image from the complement of the relative exceptional divisor. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

private abbrev R := CertifiedFrameRing
private abbrev P := MvPolynomial (Fin 5) R

private theorem relativeExtractedMonomial_dvd_boundaryPower (A : Type) [CommRing A] (a : Fin 29) :
    ∃ n : ℕ, (relativeToricExceptionalMonomial a : MvPolynomial (Fin 5) A) ∣ (relativeExceptionalBoundaryEquation a)^n := by
  let P₁ := MvPolynomial (Fin 5) A
  let E := chartExceptionalAxes a
  let n : ℕ := ∑ i, minimumExponent a i
  have hBoundary : relativeExceptionalBoundaryEquation (A := A) a =
      monomial (Finsupp.indicator E (fun _ _ => 1)) 1 := by
    change ∏ i ∈ E, (X i : P₁) = _
    simpa only [pow_one] using (MvPolynomial.prod_X_pow (R := A) (fun _ : Fin 5 => 1) E)
  have hExtract : relativeToricExceptionalMonomial (R := A) a = monomial (minPower a) 1 := by
    unfold relativeToricExceptionalMonomial
    rw [MvPolynomial.prod_X_pow]
    apply congrArg (fun d : Fin 5 →₀ ℕ => monomial d (1 : A))
    ext i
    simp [minPower,Finsupp.indicator_apply]
  refine ⟨n,?_⟩
  rw [hExtract,hBoundary,monomial_pow,one_pow]
  apply monomial_dvd_monomial.mpr
  refine ⟨Or.inr ?_,dvd_rfl⟩
  intro i
  change minimumExponent a i ≤ n * (Finsupp.indicator E (fun _ _ => 1)) i
  by_cases hi : i ∈ E
  · rw [Finsupp.indicator_apply,dif_pos hi,mul_one]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · rw [chart_coordinate_minimum_zero a i (by simpa [E,chartExceptionalAxes] using hi)]
    exact Nat.zero_le _

/-- Each of the 29 charts uses the strict polynomial as its actual image
ideal, and this polynomial has relative transverse coordinates on the exceptional fibre. -/
theorem exists_certifiedRelativeStrictChartIdeal (j : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial R, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      let F := X NewtonVariable.z ^ 2 + rename branchToNewton (branchCorrection D (certifiedRelativeFramedBranch j))
      ∀ a : Fin 29,
        let g := relativeStrictPolynomial a F
        let s := relativeExceptionalBoundaryEquation (A := R) a
        (hypersurfaceOpenInAmbient (relativeToricMap a F) s).ker = (hypersurfaceInAmbient g).ker ∧
        (∀ (q : CertifiedCubicPlaneParameter) (y : Fin 5 → ℂ),
          monomialMap a y = 0 → eval y (g.map (certifiedFrameEval q)) = 0 →
          RelativeEtaleBoundaryCoordinates (certifiedFrameEval q) y g ∧
            ∃ i : Fin 5, y i ≠ 0 ∧ eval y (pderiv i (g.map (certifiedFrameEval q))) ≠ 0) ∧
        ∀ q : CertifiedCubicPlaneParameter,
          let f := MvPolynomial.map (σ := Fin 5) (certifiedFrameEval q)
          (hypersurfaceOpenInAmbient (f (relativeToricMap a F)) (f s)).ker = (hypersurfaceInAmbient (f g)).ker ∧
          ∃ u : Spec (CommRingCat.of (hypersurfaceRing (f g))) ⟶ Spec (CommRingCat.of (hypersurfaceRing g)),
            IsPullback u (hypersurfaceInAmbient (f g)) (hypersurfaceInAmbient g) (Spec.map (CommRingCat.ofHom f)) := by
  obtain ⟨D,hD₃,hD,h⟩ := exists_certifiedRelativeToricAtlas j
  refine ⟨D,hD₃,hD,?_⟩
  dsimp only
  intro a
  obtain ⟨hEq,hEt,hNot⟩ := h a
  obtain ⟨n,hDvd⟩ := relativeExtractedMonomial_dvd_boundaryPower R a
  refine ⟨?_,hEt,?_⟩
  · rw [hEq]
    exact (hypersurfaceOpenInAmbient_factor_ker _ _ _ n hDvd).trans
      (hypersurfaceOpenInAmbient_ker _ _ (certifiedStrictBoundary_regular a _ hNot))
  · intro q
    let f := MvPolynomial.map (σ := Fin 5) (certifiedFrameEval q)
    let g := relativeStrictPolynomial a (X NewtonVariable.z ^ 2 + rename branchToNewton
      (branchCorrection D (certifiedRelativeFramedBranch j)))
    let s := relativeExceptionalBoundaryEquation (A := R) a
    refine ⟨?_,?_⟩
    · rw [hEq,map_mul]
      have hDvd' : f (relativeToricExceptionalMonomial a) ∣ (f s)^n := by
        simpa only [f,map_pow] using map_dvd f hDvd
      have hs : f s = chartExceptionalEquation a := by
        simp [f,s,relativeExceptionalBoundaryEquation,chartExceptionalEquation]
      have hReg : IsRegular (Ideal.Quotient.mk (Ideal.span {f g}) (f s)) := by
        rw [hs,chartExceptionalEquation,map_prod]
        exact IsRegular.prod (fun i hi => principalQuotient_regular_of_prime (X_prime (i := i)) (hNot i hi q))
      exact (hypersurfaceOpenInAmbient_factor_ker _ _ _ n hDvd').trans (hypersurfaceOpenInAmbient_ker _ _ hReg)
    · let : Algebra P (MvPolynomial (Fin 5) ℂ) := f.toAlgebra
      have hI : (Ideal.span ({g} : Set P)).map f = Ideal.span {f g} := by rw [Ideal.map_span,Set.image_singleton]
      have H : ∃ u, IsPullback u
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((Ideal.span ({g} : Set P)).map f))))
          (hypersurfaceInAmbient g) (Spec.map (CommRingCat.ofHom f)) :=
        ⟨_,OAI.AlgebraicGeometry.Resolution.Blowups.Affine.QuotientBaseChange.Construction.affineQuotient_baseChange_isPullback
          (S := MvPolynomial (Fin 5) ℂ) (Ideal.span ({g} : Set P))⟩
      rw [hI] at H
      exact H

#print axioms exists_certifiedRelativeStrictChartIdeal

end
end MumfordUpstream.CubicAmbientTopology
