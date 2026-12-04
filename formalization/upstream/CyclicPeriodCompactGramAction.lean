import MumfordUpstream.CyclicPeriodCompactGramSignature

/-! The complex coordinates on the inverse deck character intertwine
the actual base change of any endomorphism of the compact primitive
space. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne.CM
open scoped Matrix TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1) (hRoot : IsPrimitiveRoot ζ b.coverDegree)

private abbrev K := PrimitiveDeckField b
private abbrev V := (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range
private abbrev E := compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹
private abbrev σ := primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv
private abbrev S := compactPrimitiveQuadraticSplit b p hp ζ hζ (σ b ζ hRoot) true
private abbrev J := compactPrimitiveBettiInclusion b p hp ζ hζ

private theorem splitVector_map (F : V b p hp ζ hζ →ₗ[K b] V b p hp ζ hζ)
    (x : V b p hp ζ hζ) :
    (F.restrictScalars ℚ).baseChange ℂ (S b p hp ζ hζ hRoot x) =
      S b p hp ζ hζ hRoot (F x) := by
  let θ := primitiveDeckImaginary b
  let D := compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ θ
  have hD : F (D x) = D (F x) := by
    change F (compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ θ x) =
      compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ θ (F x)
    rw [← compactPrimitiveDeck_smul,← compactPrimitiveDeck_smul,map_smul]
  change (F.restrictScalars ℚ).baseChange ℂ
      ((2 : ℂ)⁻¹ • ((1 : ℂ) ⊗ₜ[ℚ] x + ((σ b ζ hRoot) θ)⁻¹ ⊗ₜ[ℚ] D x)) =
    (2 : ℂ)⁻¹ • ((1 : ℂ) ⊗ₜ[ℚ] F x + ((σ b ζ hRoot) θ)⁻¹ ⊗ₜ[ℚ] D (F x))
  simp only [map_smul,map_add,LinearMap.baseChange_tmul,LinearMap.restrictScalars_apply,hD]

private theorem splitVector_add (x y : V b p hp ζ hζ) :
    S b p hp ζ hζ hRoot (x+y) = S b p hp ζ hζ hRoot x + S b p hp ζ hζ hRoot y := by
  unfold S compactPrimitiveQuadraticSplit
  simp only [ite_true,map_add,TensorProduct.tmul_add,smul_add]
  abel

private theorem splitVector_betti_character (x : V b p hp ζ hζ) :
    J b p hp ζ hζ (S b p hp ζ hζ hRoot x) ∈ E b p hp ζ hζ := by
  have h := compactPrimitiveQuadraticSplit_deck b p hp ζ hζ ζ⁻¹ hRoot.inv true x
  change (compactPeriodPrimitiveDeck b p hp ζ hζ).baseChange ℂ (S b p hp ζ hζ hRoot x) =
    ζ⁻¹ • S b p hp ζ hζ hRoot x at h
  have h' := congrArg (J b p hp ζ hζ) h
  rw [compactPrimitiveBettiInclusion_deck,map_smul] at h'
  exact sub_eq_zero.mpr h'

private theorem splitVector_smul (a : K b) (x : V b p hp ζ hζ) :
    S b p hp ζ hζ hRoot (a • x) = σ b ζ hRoot a • S b p hp ζ hζ hRoot x := by
  let F : V b p hp ζ hζ →ₗ[K b] V b p hp ζ hζ := a • LinearMap.id
  have hF : F.restrictScalars ℚ = compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ a := by
    apply LinearMap.ext
    intro y
    exact compactPrimitiveDeck_smul b p hp ζ hζ a y
  have h := splitVector_map b p hp ζ hζ hRoot F x
  rw [hF] at h
  change _ = S b p hp ζ hζ hRoot (a • x) at h
  rw [← h]
  exact compactPeriodPrimitiveDeckFieldAction_character b p hp ζ hζ hRoot.inv a _
    (splitVector_betti_character b p hp ζ hζ hRoot x)

/-- Coordinate vectors obtained by splitting the rational basis carry
the literal matrix of the original endomorphism at the selected
embedding. -/
theorem compactPrimitiveBetti_coordinates_endomorphism
    (f : Basis (Fin 6) (K b) (V b p hp ζ hζ))
    (g : (Fin 6 → ℂ) ≃ₗ[ℂ] E b p hp ζ hζ)
    (hg : ∀ x, (g x).val = ∑ i, x i • J b p hp ζ hζ (S b p hp ζ hζ hRoot (f i)))
    (F : V b p hp ζ hζ →ₗ[K b] V b p hp ζ hζ) (x : Fin 6 → ℂ) :
    (g ((σ b ζ hRoot).toRingHom.mapMatrix (LinearMap.toMatrix f f F) *ᵥ x)).val =
      J b p hp ζ hζ ((F.restrictScalars ℚ).baseChange ℂ (∑ i, x i • S b p hp ζ hζ hRoot (f i))) := by
  let v := S b p hp ζ hζ hRoot
  let J := J b p hp ζ hζ
  let Fℂ := (F.restrictScalars ℚ).baseChange ℂ
  let s : V b p hp ζ hζ →ₛₗ[(σ b ζ hRoot).toRingHom] Complexification (V b p hp ζ hζ) :=
    { toFun := v
      map_add' := splitVector_add b p hp ζ hζ hRoot
      map_smul' := splitVector_smul b p hp ζ hζ hRoot }
  have hcol (j : Fin 6) : Fℂ (v (f j)) = ∑ i, σ b ζ hRoot (f.repr (F (f j)) i) • v (f i) := by
    rw [splitVector_map]
    change s (F (f j)) = _
    have he := congrArg s (f.sum_repr (F (f j)))
    simp only [map_sum,map_smulₛₗ] at he
    exact he.symm
  have hEval : J (Fℂ (∑ j, x j • v (f j))) =
      ∑ j, x j • (∑ i, σ b ζ hRoot (f.repr (F (f j)) i) • J (v (f i))) := by
    simp only [map_sum,map_smul,hcol]
  rw [hg,hEval]
  simp only [Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,LinearMap.toMatrix_apply,
    Finset.sum_smul,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul,mul_comm]
  rfl

#print axioms compactPrimitiveBetti_coordinates_endomorphism

end

end MumfordUpstream.CyclicPeriodCompactCurve
