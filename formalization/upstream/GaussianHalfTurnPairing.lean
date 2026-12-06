import MumfordUpstream.CyclicPeriodIntersectionDeck
import MumfordUpstream.PeriodIntervalChainNaturality

/-! For the fourth-root cover an interval minus its half-turn already
lies in the primitive part. Only two ordinary intersections enter its
opposite-character pairing. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Finset Module Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ^4 = 1)

private abbrev b := CoverType.gaussian
private abbrev L := compactPeriodRationalH1 b p hp
private abbrev f := compactPeriodDeckPointMap b p hp ζ hζ
private abbrev T (K : Subfield ℂ) := compactPeriodHomologyDeck K b p hp ζ hζ
private abbrev Q (K : Subfield ℂ) (z : K) := compactPeriodHomologyCharacterProjection K b p hp ζ hζ z
private abbrev X := schemePointSpace (compactPeriodOver b p hp)

private theorem halfTurn_involution :
    (f p hp ζ hζ ≫ f p hp ζ hζ) ≫ (f p hp ζ hζ ≫ f p hp ζ hζ) = 𝟙 (X p hp) := by
  let a := ζ*ζ
  have ha : a^b.coverDegree = 1 := by
    change (ζ*ζ)^4 = 1
    rw [mul_pow,hζ,one_mul]
  have h := deckPointMap_comp b p hp ζ ζ hζ hζ
  change f p hp ζ hζ ≫ f p hp ζ hζ = compactPeriodDeckPointMap b p hp a ha at h
  rw [h,deckPointMap_comp]
  have hA : a*a = 1 := by
    calc
      a*a = ζ^4 := by dsimp [a]; ring
      _ = 1 := hζ
  have hPoint {x y : ℂ} (hx : x^b.coverDegree = 1) (hy : y^b.coverDegree = 1) (he : x=y) :
      compactPeriodDeckPointMap b p hp x hx = compactPeriodDeckPointMap b p hp y hy := by
    subst y
    rfl
  rw [hPoint _ (one_pow _) hA]
  have hi : (compactPeriodDeckOver b p hp 1 (one_pow _)).hom = 𝟙 _ := by
    apply CategoryTheory.Over.OverMorphism.ext
    exact congrArg Iso.hom (compactPeriodDeck_one b p hp)
  unfold compactPeriodDeckPointMap
  rw [hi]
  exact schemeComplexPointsFunctor.map_id _

/-- An actual interval minus its deck half-turn is anti-invariant
under the same half-turn on rational homology. -/
theorem gaussianIntervalDifference_halfTurn_neg
    (a : TopCat.I ⟶ X p hp)
    (h₀ : (f p hp ζ hζ ≫ f p hp ζ hζ) (a 0) = a 0)
    (h₁ : (f p hp ζ hζ ≫ f p hp ζ hζ) (a 1) = a 1) :
    let g := f p hp ζ hζ ≫ f p hp ζ hζ
    let D := (singularHomologyPushforward (R := ℚ) (f p hp ζ hζ) 1).hom
    let u := ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a g h₀ h₁)
    (D^2) u = -u := by
  dsimp only
  let g := f p hp ζ hζ ≫ f p hp ζ hζ
  let D := (singularHomologyPushforward (R := ℚ) (f p hp ζ hζ) 1).hom
  let U := periodEdgeDifference (R := ℚ) a g h₀ h₁
  have hD : D^2 = (singularHomologyPushforward (R := ℚ) g 1).hom := by
    rw [pow_two]
    let e := f p hp ζ hζ
    change ((singularHomologyPushforward (R := ℚ) e 1) ≫
      singularHomologyPushforward (R := ℚ) e 1).hom =
        (singularHomologyPushforward (R := ℚ) (e ≫ e) 1).hom
    congr 1
    simp only [Functor.map_comp, singularHomologyPushforward, simplicialHomologyPushforward,
      simplicialScalarChainMap, SSet.chainComplexMap, HomologicalComplex.homologyMap_comp]
  have h₀' : g ((a ≫ g) 0) = (a ≫ g) 0 := by
    change g (g (a 0)) = g (a 0)
    exact congrArg g.hom h₀
  have h₁' : g ((a ≫ g) 1) = (a ≫ g) 1 := by
    change g (g (a 1)) = g (a 1)
    exact congrArg g.hom h₁
  change (D^2) (ChainRepresentatives.chainClass _ 1 U) = _
  rw [hD]
  change singularHomologyPushforward (R := ℚ) g 1 (ChainRepresentatives.chainClass _ 1 U) = _
  rw [periodEdgeDifference_pushforward a g g g rfl h₀ h₁ h₀' h₁',← map_neg]
  apply congrArg (ChainRepresentatives.chainClass _ 1)
  apply Subtype.ext
  change periodEdge (R := ℚ) ((a ≫ g) ≫ g) - periodEdge (R := ℚ) (a ≫ g) =
    -(periodEdge (R := ℚ) (a ≫ g) - periodEdge (R := ℚ) a)
  rw [Category.assoc a g g,halfTurn_involution p hp ζ hζ,Category.comp_id,neg_sub]

theorem gaussianHalfTurnIntersection (K : Subfield ℂ) (z : K) (hz : z^2 = -1)
    (u v : L p hp)
    (hHalf : (T p hp ζ hζ K ^ 2) ((1 : K) ⊗ₜ[ℚ] v) = -((1 : K) ⊗ₜ[ℚ] v)) :
    (compactPeriodCurveIntersectionForm b p hp).baseChange K
      (Q p hp ζ hζ K z⁻¹ ((1 : K) ⊗ₜ[ℚ] u)) (Q p hp ζ hζ K z ((1 : K) ⊗ₜ[ℚ] v)) =
    (2 : K)⁻¹ * (algebraMap ℚ K (compactPeriodCurveIntersection b p hp u v) +
      z * algebraMap ℚ K (compactPeriodCurveIntersection b p hp u
        (singularHomologyPushforward (R := ℚ) (f p hp ζ hζ) 1 v))) := by
  let U := (1 : K) ⊗ₜ[ℚ] u
  let V := (1 : K) ⊗ₜ[ℚ] v
  let T := T p hp ζ hζ K
  let B := (compactPeriodCurveIntersectionForm b p hp).baseChange K
  have hz₄ : z^4 = 1 := by rw [show (4 : ℕ) = 2*2 by decide,pow_mul,hz,neg_sq,one_pow]
  have hz₃ : z^3 = -z := by rw [pow_succ',hz,mul_neg,mul_one]
  have hInv : (z⁻¹)^b.coverDegree = 1 := by
    change (z⁻¹)^4 = 1
    rw [inv_pow,hz₄,inv_one]
  have hCube : (T^3) V = -(T V) := by
    rw [show (3 : ℕ) = 2+1 by decide,pow_succ',End.mul_apply,hHalf,map_neg]
  have hSquare : (T^2) V = -V := hHalf
  have hB₀ : B U V = algebraMap ℚ K (compactPeriodCurveIntersection b p hp u v) := by
    simp [U,V,B,compactPeriodCurveIntersectionForm_apply,LinearMap.BilinForm.baseChange_tmul]
  have hB₁ : B U (T V) = algebraMap ℚ K (compactPeriodCurveIntersection b p hp u
      (singularHomologyPushforward (R := ℚ) (f p hp ζ hζ) 1 v)) := by
    simp [U,V,T,B,compactPeriodHomologyDeck,LinearMap.baseChange_tmul,
      compactPeriodCurveIntersectionForm_apply,LinearMap.BilinForm.baseChange_tmul]
  have hProj := compactPeriodProjectedIntersection_opposite b p hp ζ hζ K z⁻¹ hInv U V
  rw [inv_inv] at hProj
  rw [hProj]
  let term (k : ℕ) : K := z^k • B U ((T^k) V)
  change (4 : K)⁻¹ • (∑ k ∈ range 4, term k) = _
  rw [show (∑ k ∈ range 4, term k) = _ from sum_range_succ term 3,
    show (∑ k ∈ range 3, term k) = _ from sum_range_succ term 2,
    show (∑ k ∈ range 2, term k) = _ from sum_range_succ term 1,sum_range_one]
  change ((4 : K)⁻¹) • (z^0 • B U ((T^0) V) + z^1 • B U ((T^1) V) +
    z^2 • B U ((T^2) V) + z^3 • B U ((T^3) V)) = _
  simp only [pow_zero,End.one_apply,pow_one,hSquare,hCube,hz₃,hz,map_neg,smul_eq_mul,hB₀,hB₁]
  ring

#print axioms gaussianHalfTurnIntersection
#print axioms gaussianIntervalDifference_halfTurn_neg

end

end MumfordUpstream.CyclicPeriodCompactCurve
