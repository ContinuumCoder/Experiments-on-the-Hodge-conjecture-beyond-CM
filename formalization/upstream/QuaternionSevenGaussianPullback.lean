import MumfordUpstream.QuaternionSevenGaussianArithmetic
import MumfordUpstream.QuaternionCertifiedCurvePullback

/-! The compact curve correspondence for the two real components of the
conductor-seven quaternion datum with Gaussian action. -/

namespace Mumford.QuaternionHodgeStructure

open CategoryTheory Module Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CubicAmbientTopology
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM WeightOne.CM

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev b := CoverType.gaussian
private abbrev K := PrimitiveDeckField b
private abbrev θ := primitiveDeckImaginary b
private abbrev ζ := positivePrimitiveDeckRoot b
private abbrev hRoot := positivePrimitiveDeckRoot_isPrimitive b
private abbrev hζ := hRoot.pow_eq_one

variable {F E : Type}
  [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [IsScalarTower ℚ F E]
  [Algebra K ℂ] [IsScalarTower ℚ K ℂ] [Algebra K E] [IsScalarTower ℚ K E] [FiniteDimensional K E]

private abbrev Aux (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

/-- The explicit rational Hermitian comparison for the conductor-seven
cubic supplies the compact auxiliary curve and its algebraic map. -/
theorem exists_seventh_gaussian_auxiliary_curve_pullback
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hLabels : ∀ i x, τ i (algebraMap F E x) = labels i x)
    (m : MarkedPeriod E) (hE : finrank K E = 3)
    (μ : F) (e : Basis (Fin 3) ℚ F) (he : ∀ j, e j = μ ^ j.val)
    (hμ : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0)
    (t : F) (hScale : t = -1 ∨ t = μ)
    (hξ : m.ξ = algebraMap K E (-θ) * algebraMap F E t)
    (hη : m.η = -(algebraMap F E μ * m.ξ))
    (B : CMKnownResults.CM.HodgeRealization (Aux m))
    (hOrient : ∀ σ : Emb E, m.orient σ = true ↔
      σ (algebraMap K E (primitiveDeckRoot b)) = ζ⁻¹) :
    ∃ (a : Fin 3 → ℂ) (lambda : ℂ) (x : Fin 5 → ℂ),
      let t := fixedBranchSlice a lambda x
      ∃ hq : Function.Injective t.points, t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        ∃ (g : (compactPeriodVariety b t.points hq).toOver ⟶ B.abelianVariety.toOver) (k c : ℚ),
          0 < k ∧ c ≠ 0 ∧ ∀ u v, compactPeriodRationalCup b t.points hq
            (pullback g 1 (B.comparison u)) (pullback g 1 (B.comparison v)) =
              (k^2*c) * m.auxiliaryTracePolarization.form u v := by
  obtain ⟨c,hc,f,hf⟩ := markedAuxiliaryHermitian_isometry_of_seventh_cubic_with_scale
    τ labels hLabels m hE μ e he hμ (-θ) (Or.inr rfl) t hScale hξ hη
  obtain ⟨a,lambda,x,hq,hCert,_,g,k,r,hk,hr,_,hCup⟩ :=
    exists_certified_marked_auxiliary_curve_pullback b m ζ hζ B hRoot hOrient
      gaussianReferenceBranch gaussianReferenceBranch_injective f c hc hf
  exact ⟨a,lambda,x,hq,hCert,g,k,r,hk,hr,hCup⟩

#print axioms exists_seventh_gaussian_auxiliary_curve_pullback

end

end Mumford.QuaternionHodgeStructure
