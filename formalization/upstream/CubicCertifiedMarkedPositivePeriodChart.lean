import MumfordUpstream.CubicCertifiedPositivePeriodChart

/-! The positive open period chart with its original compact reference,
closed words, and the compact period class of every certified member. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.IntegralProjectiveAlgebraicFilteredImage
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

private abbrev P (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  schemePointSpace (compactPeriodOver b p hp)

/-- Every point of the same positive open chart has a certified algebraic
parameter, a deck-equivariant compact marking, and the exact nonzero
primitive holomorphic class realizing its displayed coordinate. -/
theorem exists_certified_marked_positive_period_chart (b : CoverType) (ζ : ℂ)
    (hζ : ζ ^ b.coverDegree = 1) (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (restriction : PeriodBranchRestriction := none) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ),
      let p := (fixedBranchSlice a lambdaValue x).points
      ∃ (hp : Function.Injective p) (W : Fin 6 → ClosedPeriodWord b p)
        (e : compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹ ≃ₗ[ℂ] (Fin 6 → ℂ))
        (U : Set (Fin 5 → ℂ)),
        IsOpen U ∧ U.Nonempty ∧
        e.toLinearMap = (compactPeriodEvaluationCoordinates b p hp
          (fun i => (W i).singularClass (R := ℚ) (compactPeriodPathInclusion b p hp))).comp
            (compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹).subtype ∧
        ∀ y ∈ U,
          let u := (e.symm (Fin.cons 1 y)).val
          0 < (compactPeriodCupForm b p hp u u).re ∧
          ∃ s : Fin 5 → ℂ,
            let t := fixedBranchSlice a lambdaValue (x + s)
            ∃ hq : Function.Injective t.points,
              restriction.certifies t ∧
              cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma) ∧
              ∃ (g : P b p hp ≃ₜ P b t.points hq) (α : compactPeriodBettiH1 b t.points hq),
                α ≠ 0 ∧ α ∈ (compactPeriodVariety b t.points hq).pureBettiSubspace 1 0 ∧
                α ∈ compactPeriodDeckEigenspace b t.points hq ζ hζ ζ⁻¹ ∧
                Module.finrank ℂ ((compactPeriodVariety b t.points hq).pureBettiSubspace 1 0 ⊓
                  compactPeriodDeckEigenspace b t.points hq ζ hζ ζ⁻¹ : Submodule ℂ (compactPeriodBettiH1 b t.points hq)) = 1 ∧
                (∀ z, g (schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom z) =
                  schemeComplexPointsFunctor.map (compactPeriodDeckOver b t.points hq ζ hζ).hom (g z)) ∧
                ∃ c : ℂ, c ≠ 0 ∧ u = c • Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (TopCat.isoOfHomeo g).hom 1 α := by
  obtain ⟨a,lambdaValue,x,hp,W,U,hOpen,hNonempty,e,he,hImage⟩ :=
    exists_certified_reference_primitivePeriodCoordinates b ζ hζ hRoot restriction
  let p := (fixedBranchSlice a lambdaValue x).points
  let H := compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹
  have hRank : Module.finrank ℂ H = 6 := e.finrank_eq.trans (by simp)
  refine ⟨a,lambdaValue,x,hp,W,e,U,hOpen,hNonempty,he,?_⟩
  intro y hy
  obtain ⟨s,hq,hCert,hJac,g,α,hαF,hαE,hg,u,hu,h₀,hRatio⟩ := hImage y hy
  let q := (fixedBranchSlice a lambdaValue (x + s)).points
  have hU₀ : u.val ≠ 0 := by
    intro h
    have hz : u = 0 := Subtype.ext h
    apply h₀
    rw [hz, map_zero]
    rfl
  have hα₀ : α ≠ 0 := by
    intro h
    apply hU₀
    rw [hu,h,map_zero]
  have hαP := integralProjectiveBetti_H1_targetFiltration_le_pure (compactPeriodVariety b q hq) hαF
  have hPos := compactPeriodCupForm_positive b q hq α hαP hα₀
  let F := compactPeriodInverseEigenMarkingEquiv b hp hq ζ hζ g hg
  have hQrank : Module.finrank ℂ (compactPeriodDeckEigenspace b q hq ζ hζ ζ⁻¹) = 6 := F.finrank_eq.trans hRank
  let : Fact (Irreducible (coverPolynomial b q)) := ⟨coverPolynomial_irreducible b q hq⟩
  have hOne := (compactPeriodBetti_inverse_hodge_finranks b q hq ζ hζ hRoot hQrank).1
  obtain ⟨r,hr,hPair⟩ := compactPeriodCupForm_positive_scale_of_marking b hp hq ζ hζ hRoot hRank g hg
  have hUP : 0 < (compactPeriodCupForm b p hp u.val u.val).re := by
    rw [hu,hPair]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using mul_pos hr hPos
  let c := (e u 0)⁻¹
  have hVector : Fin.cons 1 y = c • e u := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (1 : ℂ) = c * e u 0
      exact (inv_mul_cancel₀ h₀).symm
    · change y j = c * e u j.succ
      have h := congrFun hRatio j
      change e u j.succ / e u 0 = y j at h
      simpa only [c,div_eq_mul_inv,mul_comm] using h.symm
  have hNormalized : e.symm (Fin.cons 1 y) = c • u := by
    rw [hVector,map_smul,e.symm_apply_apply]
  refine ⟨?_,s,hq,hCert,hJac,g,α,hα₀,hαP,hαE,hOne,hg,c,inv_ne_zero h₀,?_⟩
  · rw [hNormalized,Submodule.coe_smul]
    exact compactPeriodCupForm_positive_smul b p hp c (inv_ne_zero h₀) u.val hUP
  · rw [hNormalized,Submodule.coe_smul,hu]

#print axioms exists_certified_marked_positive_period_chart

end

end MumfordUpstream.CubicAmbientTopology
