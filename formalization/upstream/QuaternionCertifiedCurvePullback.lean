import Mumford.CyclicPeriodGeometricDescent
import MumfordUpstream.CyclicPeriodCompactPaths
import MumfordUpstream.QuaternionCertifiedPeriodFromReference
import MumfordUpstream.QuaternionAuxiliaryCurvePullback

/-! Algebraic pullback from the marked auxiliary sixfold to the certified
compact curve. -/

namespace Mumford.QuaternionHodgeStructure

open CategoryTheory MonoidalCategory Module
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open WeightOne.CM

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable (b : CoverType) {E : Type} [Field E] [NumberField E] [Algebra ℚ E]
variable [NumberField.IsCMField E]

private abbrev K := PrimitiveDeckField b

variable [Algebra (K b) E] [IsScalarTower ℚ (K b) E] [FiniteDimensional (K b) E]
variable (m : MarkedPeriod E) (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev Aux := hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem
private abbrev V (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range

private theorem compactPeriod_has_point (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Nonempty (𝟙_ (Over Foundations.Scheme.ProjectiveSpace.complexBase) ⟶
      (compactPeriodVariety b p hp).toOver) := by
  obtain ⟨t,ht⟩ := (Set.finite_range p).exists_notMem
  obtain ⟨x,_⟩ := exists_unbranchedCover_point b p t ht
  exact ⟨(compactPeriodPathInclusion b p hp) x⟩

/-- A reference Hermitian comparison yields an actual algebraic map
from a certified compact curve to the marked sixfold. The degree-one
pullback and its primitive cup pairing have explicit rational scales. -/
theorem exists_certified_marked_auxiliary_curve_pullback
    (B : CMKnownResults.CM.HodgeRealization (Aux m))
    (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (hOrient : ∀ σ : Emb E, m.orient σ = true ↔
      σ (algebraMap (K b) E (primitiveDeckRoot b)) = ζ⁻¹)
    (p₀ : IncidenceIndex → ℂ) (hp₀ : Function.Injective p₀)
    (e₀ : (E × E) ≃ₗ[K b] V b ζ hζ p₀ hp₀) (c₀ : ℚ) (hc₀ : c₀ ≠ 0)
    (he₀ : ∀ x y, compactPrimitiveHermitian b p₀ hp₀ ζ hζ (e₀ x) (e₀ y) =
      algebraMap ℚ (K b) c₀ * markedAuxiliaryHermitian b m x y)
    (restriction : PeriodBranchRestriction := none) :
    ∃ (a : Fin 3 → ℂ) (lambda : ℂ) (x : Fin 5 → ℂ),
      let t := fixedBranchSlice a lambda x
      ∃ hq : Function.Injective t.points, restriction.certifies t ∧
        ∃ (e : (E × E) ≃ₗ[K b] V b ζ hζ t.points hq)
          (g : (compactPeriodVariety b t.points hq).toOver ⟶ B.abelianVariety.toOver) (k c : ℚ),
          0 < k ∧ c ≠ 0 ∧ (∀ u, pullback g 1 (B.comparison u) = k • (e u).val) ∧
          ∀ u v, compactPeriodRationalCup b t.points hq (pullback g 1 (B.comparison u))
            (pullback g 1 (B.comparison v)) = (k^2*c) * m.auxiliaryTracePolarization.form u v := by
  obtain ⟨a,l,x,hq,hCert,e,c,hc,hIso,hL⟩ :=
    exists_certified_marked_auxiliary_period_of_reference_isometry b m ζ hζ hRoot hOrient p₀ hp₀ e₀ c₀ hc₀ he₀ restriction
  let t := fixedBranchSlice a l x
  obtain ⟨q₀⟩ := compactPeriod_has_point b t.points hq
  obtain ⟨g,k,hk,hPull,hCup⟩ :=
    exists_markedAuxiliary_curve_pullback b m t.points hq ζ hζ q₀ B hRoot c hc e hIso hL
  exact ⟨a,l,x,hq,hCert,e,g,k,c,hk,hc,hPull,hCup⟩

#print axioms exists_certified_marked_auxiliary_curve_pullback

end

end Mumford.QuaternionHodgeStructure
