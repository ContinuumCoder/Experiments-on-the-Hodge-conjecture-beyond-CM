import MumfordUpstream.CyclicPeriodPrimitiveIntervalGram

/-! The exact passage between the two character components and the
primitive quadratic Hermitian form on the compact curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
  (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev K := PrimitiveDeckField b
private abbrev V := (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range
private abbrev ψ := compactPrimitiveRationalCup b p hp ζ hζ
private abbrev θ := primitiveDeckImaginary b
private abbrev J := compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ (θ b)

private theorem theta_ne (b : CoverType) : θ b ≠ 0 := by
  intro h
  have e := primitiveDeckImaginary_sq b
  change θ b ^ 2 = _ at e
  rw [h,zero_pow (by decide : 2 ≠ 0),zero_eq_neg] at e
  have hzero : primitiveDeckImaginarySquare b = 0 :=
    (algebraMap ℚ (K b)).injective (e.trans (map_zero _).symm)
  cases b <;> norm_num [primitiveDeckImaginarySquare] at hzero

private theorem imaginary_action_twice (x : V b p hp ζ hζ) :
    J b p hp ζ hζ (J b p hp ζ hζ x) = (-primitiveDeckImaginarySquare b) • x := by
  let ρ := compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ
  change ρ (θ b) (ρ (θ b) x) = _
  rw [← End.mul_apply,← map_mul,← pow_two,show θ b^2 = _ from primitiveDeckImaginary_sq b,
    ← map_neg,ρ.commutes,Module.algebraMap_end_apply]

variable {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] (ι : K b →ₐ[ℚ] L)

omit [CharZero L] in
private theorem embeddedTheta_sq : ι (θ b) ^ 2 = -algebraMap ℚ L (primitiveDeckImaginarySquare b) := by
  simpa only [map_pow,map_neg,AlgHom.commutes] using congrArg ι (primitiveDeckImaginary_sq b)

/-- The normalized eigenvector with imaginary eigenvalue of the chosen
sign, formed from one rational primitive Betti vector. -/
def compactPrimitiveQuadraticSplit (pos : Bool) (x : V b p hp ζ hζ) :
    L ⊗[ℚ] V b p hp ζ hζ :=
  (2 : L)⁻¹ •
    ((1 : L) ⊗ₜ[ℚ] x +
      (if pos then (ι (θ b))⁻¹ else -(ι (θ b))⁻¹) ⊗ₜ[ℚ] (J b p hp ζ hζ) x)

theorem compactPrimitiveQuadraticSplit_sum (x : V b p hp ζ hζ) :
    compactPrimitiveQuadraticSplit b p hp ζ hζ ι true x +
      compactPrimitiveQuadraticSplit b p hp ζ hζ ι false x = (1 : L) ⊗ₜ[ℚ] x := by
  simp only [compactPrimitiveQuadraticSplit,ite_true,Bool.false_eq_true,ite_false,← smul_add,
    TensorProduct.neg_tmul]
  rw [show ((1 : L) ⊗ₜ[ℚ] x + (ι (θ b))⁻¹ ⊗ₜ[ℚ] J b p hp ζ hζ x) +
    ((1 : L) ⊗ₜ[ℚ] x + -((ι (θ b))⁻¹ ⊗ₜ[ℚ] J b p hp ζ hζ x)) =
    (2 : L) • ((1 : L) ⊗ₜ[ℚ] x) by rw [two_smul]; abel,
    inv_smul_smul₀ (two_ne_zero : (2 : L) ≠ 0)]

/-- There is no unknown scalar between the actual cup on the two
opposite eigenspaces and the quadratic Hermitian form. -/
theorem compactPrimitiveQuadraticSplit_pairing (x y : V b p hp ζ hζ) :
    LinearMap.BilinForm.baseChange L (ψ b p hp ζ hζ)
      (compactPrimitiveQuadraticSplit b p hp ζ hζ ι true x)
      (compactPrimitiveQuadraticSplit b p hp ζ hζ ι false y) =
      ι (compactPrimitiveHermitian b p hp ζ hζ x y) / (2 * ι (θ b)) := by
  let Q := ψ b p hp ζ hζ
  let j := J b p hp ζ hζ
  let t := ι (θ b)
  let d := primitiveDeckImaginarySquare b
  have hSkew : Q x (j y) = -Q (j x) y := by
    linarith only [compactPrimitiveRationalCup_imaginarySkew b p hp ζ hζ x y]
  have hTwice : Q (j x) (j y) = d * Q x y := by
    have h := compactPrimitiveRationalCup_imaginarySkew b p hp ζ hζ x (j y)
    change Q (j x) (j y) = -Q x (j (j y)) at h
    rw [h,imaginary_action_twice,map_smul]
    simp [d,smul_eq_mul]
  have ht : t^2 = - algebraMap ℚ L d := embeddedTheta_sq b ι
  have hn : t ≠ 0 := (map_ne_zero ι).mpr (theta_ne b)
  change LinearMap.BilinForm.baseChange L Q
    ((2 : L)⁻¹ • ((1 : L) ⊗ₜ[ℚ] x + t⁻¹ ⊗ₜ[ℚ] j x))
    ((2 : L)⁻¹ • ((1 : L) ⊗ₜ[ℚ] y + (-t⁻¹) ⊗ₜ[ℚ] j y)) =
    ι (algebraMap ℚ (K b) (Q (j x) y) + θ b * algebraMap ℚ (K b) (Q x y)) / (2 * t)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,map_add,LinearMap.add_apply,
    LinearMap.BilinForm.baseChange_tmul,one_mul,mul_one,Algebra.smul_def,hSkew,hTwice,map_mul,map_neg,
    AlgHom.commutes]
  rw [show algebraMap ℚ L d = -t^2 by linear_combination ht]
  field_simp
  ring

#print axioms compactPrimitiveQuadraticSplit_pairing

private theorem compactPrimitiveQuadraticSplit_aux_eigen
    (ν : L) (hν : ν ≠ 0) (hν₂ : ν^2 = (ι (θ b))^2) (x : V b p hp ζ hζ) :
    (J b p hp ζ hζ).baseChange L
      ((2 : L)⁻¹ • ((1 : L) ⊗ₜ[ℚ] x + ν⁻¹ ⊗ₜ[ℚ] (J b p hp ζ hζ) x)) =
      ν • ((2 : L)⁻¹ • ((1 : L) ⊗ₜ[ℚ] x + ν⁻¹ ⊗ₜ[ℚ] (J b p hp ζ hζ) x)) := by
  let j := J b p hp ζ hζ
  let d := primitiveDeckImaginarySquare b
  have hsc : (-primitiveDeckImaginarySquare b) • (ν⁻¹ : L) = ν := by
    rw [Algebra.smul_def,map_neg,← embeddedTheta_sq b ι,← hν₂,pow_two,
      mul_inv_cancel_right₀ hν]
  simp only [map_smul,map_add,LinearMap.baseChange_tmul,imaginary_action_twice,
    TensorProduct.tmul_smul,smul_comm ν ((2 : L)⁻¹)]
  apply congrArg ((2 : L)⁻¹ • ·)
  rw [smul_add,TensorProduct.smul_tmul',TensorProduct.smul_tmul']
  rw [hsc]
  change (1 : L) ⊗ₜ[ℚ] j x + ν ⊗ₜ[ℚ] x =
    (ν * 1) ⊗ₜ[ℚ] x + (ν * ν⁻¹) ⊗ₜ[ℚ] j x
  rw [mul_one,mul_inv_cancel₀ hν,add_comm]

/-- The two explicit vectors lie in the actual opposite eigenspaces
for the imaginary element in the deck algebra. -/
theorem compactPrimitiveQuadraticSplit_eigen (pos : Bool) (x : V b p hp ζ hζ) :
    (J b p hp ζ hζ).baseChange L (compactPrimitiveQuadraticSplit b p hp ζ hζ ι pos x) =
      (if pos then ι (θ b) else -ι (θ b)) • compactPrimitiveQuadraticSplit b p hp ζ hζ ι pos x := by
  cases pos
  · have h := compactPrimitiveQuadraticSplit_aux_eigen b p hp ζ hζ ι (-ι (θ b))
      (neg_ne_zero.mpr ((map_ne_zero ι).mpr (theta_ne b))) (by rw [neg_sq]) x
    have hInv : (-ι (θ b))⁻¹ = -(ι (θ b))⁻¹ := inv_neg
    rw [hInv] at h
    exact h
  · simpa only [compactPrimitiveQuadraticSplit,ite_true] using
      compactPrimitiveQuadraticSplit_aux_eigen b p hp ζ hζ ι (ι (θ b)) ((map_ne_zero ι).mpr (theta_ne b)) rfl x

private def rootSlope : CoverType → ℚ
  | .gaussian => 1
  | .eisenstein => 1 / 2

private def rootShift : CoverType → ℚ
  | .gaussian => 0
  | .eisenstein => 1 / 2

private theorem root_eq_imaginary (b : CoverType) :
    primitiveDeckRoot b = rootSlope b • θ b + algebraMap ℚ (K b) (rootShift b) := by
  cases b
  · simp [rootSlope,rootShift,primitiveDeckImaginary]
  · simp only [rootSlope,rootShift,primitiveDeckImaginary,Algebra.smul_def,
      map_div₀,map_one,map_ofNat]
    ring

/-- The sign of the imaginary eigenvector selects the corresponding
primitive root of the actual deck pullback. -/
theorem compactPrimitiveQuadraticSplit_deck (z : L) (hz : IsPrimitiveRoot z b.coverDegree)
    (pos : Bool) (x : V b p hp ζ hζ) :
    let σ := primitiveDeckFieldEmbedding b z hz
    let v := compactPrimitiveQuadraticSplit b p hp ζ hζ σ pos x
    (compactPeriodPrimitiveDeck b p hp ζ hζ).baseChange L v = (if pos then z else z⁻¹) • v := by
  dsimp only
  let σ := primitiveDeckFieldEmbedding b z hz
  let v := compactPrimitiveQuadraticSplit b p hp ζ hζ σ pos x
  let ρ := compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ
  let t := if pos then σ (θ b) else -σ (θ b)
  let a := rootSlope b
  let c := rootShift b
  have hRoot := root_eq_imaginary b
  change primitiveDeckRoot b = a • θ b + algebraMap ℚ (K b) c at hRoot
  have he := compactPrimitiveQuadraticSplit_eigen b p hp ζ hζ σ pos x
  change (J b p hp ζ hζ).baseChange L v = t • v at he
  have hR : (if pos then z else z⁻¹) = algebraMap ℚ L a * t + algebraMap ℚ L c := by
    have hσ : σ (primitiveDeckRoot b) = z := primitiveDeckFieldEmbedding_root b z hz
    cases pos
    · have h := congrArg (σ.comp (primitiveDeckConjugation b).toAlgHom) hRoot
      simpa only [t,Bool.false_eq_true,ite_false,AlgHom.comp_apply,AlgEquiv.coe_algHom,
        primitiveDeckConjugation_root,map_inv₀,hσ,map_add,map_smul,map_mul,primitiveDeckImaginary_conjugation,
        AlgEquiv.commutes,AlgHom.commutes,map_neg,Algebra.smul_def] using h
    · have h := congrArg σ hRoot
      simpa only [t,ite_true,hσ,map_add,map_smul,map_mul,AlgHom.commutes,Algebra.smul_def] using h
  have hD : compactPeriodPrimitiveDeck b p hp ζ hζ = a • J b p hp ζ hζ + c • 1 := by
    rw [← compactPeriodPrimitiveDeckFieldAction_root b p hp ζ hζ]
    change ρ (primitiveDeckRoot b) = _
    rw [hRoot,map_add,map_smul,ρ.commutes,Algebra.algebraMap_eq_smul_one]
  change (compactPeriodPrimitiveDeck b p hp ζ hζ).baseChange L v = (if pos then z else z⁻¹) • v
  rw [hD,LinearMap.baseChange_add,LinearMap.baseChange_smul,LinearMap.baseChange_smul,
    LinearMap.baseChange_one,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    End.one_apply,he,hR,add_smul,mul_smul]
  simp only [IsScalarTower.algebraMap_smul]

/-- On any quadratic-field basis, the determinant of the opposite
character pairing is the Hermitian determinant times the exact
sixth power of the imaginary coefficient. -/
theorem compactPrimitiveQuadraticSplit_det
    (e : Basis (Fin 6) (K b) (V b p hp ζ hζ)) :
    (Matrix.of fun i j =>
      LinearMap.BilinForm.baseChange L (ψ b p hp ζ hζ)
        (compactPrimitiveQuadraticSplit b p hp ζ hζ ι true (e j))
        (compactPrimitiveQuadraticSplit b p hp ζ hζ ι false (e i))).det =
    (2 * ι (θ b))⁻¹ ^ 6 * ι (compactPrimitiveHermitianGram b p hp ζ hζ e).det := by
  have hMat : (Matrix.of fun i j =>
      LinearMap.BilinForm.baseChange L (ψ b p hp ζ hζ)
        (compactPrimitiveQuadraticSplit b p hp ζ hζ ι true (e j))
        (compactPrimitiveQuadraticSplit b p hp ζ hζ ι false (e i))) =
      (2 * ι (θ b))⁻¹ • (compactPrimitiveHermitianGram b p hp ζ hζ e).map ι := by
    ext i j
    rw [Matrix.of_apply,compactPrimitiveQuadraticSplit_pairing,Matrix.smul_apply,smul_eq_mul]
    change _ = (2 * ι (θ b))⁻¹ * ι (compactPrimitiveHermitian b p hp ζ hζ (e j) (e i))
    rw [div_eq_mul_inv,mul_comm]
  rw [hMat,det_smul,Fintype.card_fin]
  exact congrArg (((2 * ι (θ b))⁻¹ ^ 6) * ·)
    (RingHom.map_det ι.toRingHom (compactPrimitiveHermitianGram b p hp ζ hζ e)).symm

#print axioms compactPrimitiveQuadraticSplit_eigen
#print axioms compactPrimitiveQuadraticSplit_deck
#print axioms compactPrimitiveQuadraticSplit_det

end

end MumfordUpstream.CyclicPeriodCompactCurve
