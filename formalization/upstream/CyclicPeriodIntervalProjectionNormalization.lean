import MumfordUpstream.CyclicPeriodIntervalCohomology

/-! The opposite-character cup of ordinary compact interval classes, with
its exact normalization in the rational primitive Hermitian form. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ^b.coverDegree = 1)
variable (K : Subfield ℂ)

private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev V := (P b p hp ζ hζ).range
private abbrev H := (compactPeriodVariety b p hp).rationalCohomology 1
private abbrev D := compactPeriodPrimitiveDeck b p hp ζ hζ
private abbrev R := compactPeriodRationalDeck b p hp ζ hζ
private abbrev F := compactPeriodCurveDuality b p hp
private abbrev i := (V b p hp ζ hζ).subtype
private abbrev η : H b p hp →ₗ[ℚ] compactPeriodRationalH1 b p hp := (F b p hp).hom.hom
private abbrev Q (z : K) := compactPeriodHomologyCharacterProjection K b p hp ζ hζ z

private theorem compactPrimitiveDual_baseChange_deck (v : K ⊗[ℚ] V b p hp ζ hζ)
    (eigenvalue : K) (he : eigenvalue ≠ 0) (hv : (D b p hp ζ hζ).baseChange K v = eigenvalue • v) :
    compactPeriodHomologyDeck K b p hp ζ hζ
      ((η b p hp).baseChange K ((i b p hp ζ hζ).baseChange K v)) =
      eigenvalue⁻¹ • (η b p hp).baseChange K ((i b p hp ζ hζ).baseChange K v) := by
  let j := (i b p hp ζ hζ).baseChange K
  let u := (η b p hp).baseChange K
  let Rₖ := (R b p hp ζ hζ).baseChange K
  let T := compactPeriodHomologyDeck K b p hp ζ hζ
  have hComm : (R b p hp ζ hζ).comp (i b p hp ζ hζ) =
      (i b p hp ζ hζ).comp (D b p hp ζ hζ) := rfl
  have h' := congrArg (LinearMap.baseChange K) hComm
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at h'
  have hi : Rₖ (j v) = j ((D b p hp ζ hζ).baseChange K v) := LinearMap.congr_fun h' v
  have hd := compactPeriodCurveDuality_baseChange_deck b p hp ζ hζ K (j v)
  change T (u (Rₖ (j v))) = u (j v) at hd
  rw [hi,hv,map_smul,map_smul,map_smul] at hd
  calc
    T (u (j v)) = eigenvalue⁻¹ • (eigenvalue • T (u (j v))) := (inv_smul_smul₀ he _).symm
    _ = eigenvalue⁻¹ • u (j v) := congrArg (eigenvalue⁻¹ • ·) hd

private theorem compactPeriodProjectedPrimitive_of_rational (z : K) (hz : IsPrimitiveRoot z b.coverDegree)
    (pos : Bool) (x : V b p hp ζ hζ) :
    let σ := primitiveDeckFieldEmbedding b z hz
    Q b p hp ζ hζ K (if pos then z else z⁻¹) ((1 : K) ⊗ₜ[ℚ] (F b p hp).hom x.val) =
      (η b p hp).baseChange K ((i b p hp ζ hζ).baseChange K
        (compactPrimitiveQuadraticSplit b p hp ζ hζ σ pos x)) := by
  dsimp only
  let σ := primitiveDeckFieldEmbedding b z hz
  let J (e : Bool) := (η b p hp).baseChange K ((i b p hp ζ hζ).baseChange K
    (compactPrimitiveQuadraticSplit b p hp ζ hζ σ e x))
  let T := compactPeriodHomologyDeck K b p hp ζ hζ
  have hSum : J true+J false = (1 : K) ⊗ₜ[ℚ] (F b p hp).hom x.val := by
    let L := ((η b p hp).baseChange K).comp ((i b p hp ζ hζ).baseChange K)
    change L (compactPrimitiveQuadraticSplit b p hp ζ hζ σ true x) +
      L (compactPrimitiveQuadraticSplit b p hp ζ hζ σ false x) = _
    rw [← map_add L,compactPrimitiveQuadraticSplit_sum]
    change (η b p hp).baseChange K ((i b p hp ζ hζ).baseChange K ((1 : K) ⊗ₜ[ℚ] x)) =
      (1 : K) ⊗ₜ[ℚ] (η b p hp) x.val
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
    rfl
  have h₀ : z ≠ 0 := hz.ne_zero b.coverDegree_ne_zero
  have h₁ : z * z ≠ 1 := by
    rw [← pow_two]
    exact hz.pow_ne_one_of_pos_of_lt (by decide) (by cases b <;> decide)
  have h₂ : z⁻¹ * z⁻¹ ≠ 1 := by
    rw [← mul_inv]
    exact fun h => h₁ (inv_eq_one.mp h)
  have hE₁ : T (J true) = z⁻¹ • J true :=
    compactPrimitiveDual_baseChange_deck b p hp ζ hζ K _ z h₀
      (compactPrimitiveQuadraticSplit_deck b p hp ζ hζ z hz true x)
  have hE₂ : T (J false) = z • J false := by
    simpa only [inv_inv] using compactPrimitiveDual_baseChange_deck b p hp ζ hζ K _ z⁻¹
      (inv_ne_zero h₀) (compactPrimitiveQuadraticSplit_deck b p hp ζ hζ z hz false x)
  have hi : (z⁻¹)^b.coverDegree = 1 := hz.inv.pow_eq_one
  change Q b p hp ζ hζ K (if pos then z else z⁻¹) _ = J pos
  rw [← hSum,map_add]
  cases pos
  · simp only [Bool.false_eq_true,ite_false]
    rw [compactPeriodHomologyCharacterProjection_of_eigen K b p hp ζ hζ z⁻¹ z⁻¹ hi hi _ hE₁,
      compactPeriodHomologyCharacterProjection_of_eigen K b p hp ζ hζ z⁻¹ z hi hz.pow_eq_one _ hE₂,
      ite_eq_right h₂,ite_eq_left (inv_mul_cancel₀ h₀),zero_add]
  · simp only [ite_true]
    rw [compactPeriodHomologyCharacterProjection_of_eigen K b p hp ζ hζ z z⁻¹ hz.pow_eq_one hi _ hE₁,
      compactPeriodHomologyCharacterProjection_of_eigen K b p hp ζ hζ z z hz.pow_eq_one hz.pow_eq_one _ hE₂,
      ite_eq_left (mul_inv_cancel₀ h₀),ite_eq_right h₁,add_zero]

private theorem primitiveRationalCup_baseChange (x y : K ⊗[ℚ] V b p hp ζ hζ) :
    (compactPeriodRationalCup b p hp).baseChange K
      ((i b p hp ζ hζ).baseChange K x) ((i b p hp ζ hζ).baseChange K y) =
      (compactPrimitiveRationalCup b p hp ζ hζ).baseChange K x y := by
  induction x using TensorProduct.inductionOn with
  | add a c ha hc => simp only [map_add,LinearMap.add_apply,ha,hc]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add c d hc hd => simp only [map_add,hc,hd]
    | tmul c y =>
      simp only [LinearMap.baseChange_tmul,LinearMap.BilinForm.baseChange_tmul]
      rfl

/-- In the actual compact curve, the intersection of the two opposite
character averages equals the primitive Hermitian pairing with its
exact factor. No choice of basis or of intervals enters the comparison. -/
theorem compactPeriodProjectedIntersection_hermitian (z : K) (hz : IsPrimitiveRoot z b.coverDegree)
    (u v : compactPeriodRationalH1 b p hp) :
    let σ := primitiveDeckFieldEmbedding b z hz
    let a := compactPeriodPrimitiveOfHomology b p hp ζ hζ u
    let c := compactPeriodPrimitiveOfHomology b p hp ζ hζ v
    (compactPeriodCurveIntersectionForm b p hp).baseChange K
        (Q b p hp ζ hζ K z⁻¹ ((1 : K) ⊗ₜ[ℚ] u))
        (Q b p hp ζ hζ K z ((1 : K) ⊗ₜ[ℚ] v)) =
      σ (compactPrimitiveHermitian b p hp ζ hζ c a) / (2 * σ (primitiveDeckImaginary b)) := by
  dsimp only
  rw [← compactPeriodHomologyCharacterProjection_projectPrimitive b p hp ζ hζ K z⁻¹ hz.inv u,
    ← compactPeriodHomologyCharacterProjection_projectPrimitive b p hp ζ hζ K z hz v,
    show Q b p hp ζ hζ K z⁻¹ _ = _ from
      compactPeriodProjectedPrimitive_of_rational b p hp ζ hζ K z hz false
        (compactPeriodPrimitiveOfHomology b p hp ζ hζ u),
    show Q b p hp ζ hζ K z _ = _ from
      compactPeriodProjectedPrimitive_of_rational b p hp ζ hζ K z hz true
        (compactPeriodPrimitiveOfHomology b p hp ζ hζ v)]
  let σ := primitiveDeckFieldEmbedding b z hz
  let a := compactPeriodPrimitiveOfHomology b p hp ζ hζ u
  let c := compactPeriodPrimitiveOfHomology b p hp ζ hζ v
  let w₁ := compactPrimitiveQuadraticSplit b p hp ζ hζ σ false a
  let w₂ := compactPrimitiveQuadraticSplit b p hp ζ hζ σ true c
  let j := (i b p hp ζ hζ).baseChange K
  exact (compactPeriodCurveDuality_baseChange_intersection b p hp K (j w₁) (j w₂)).trans
    ((primitiveRationalCup_baseChange b p hp ζ hζ K w₂ w₁).trans
      (compactPrimitiveQuadraticSplit_pairing b p hp ζ hζ σ c a))

#print axioms compactPeriodProjectedIntersection_hermitian

end

end MumfordUpstream.CyclicPeriodCompactCurve
