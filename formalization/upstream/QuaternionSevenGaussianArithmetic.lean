import Mumford.MumfordSevenGaussianGram
import MumfordUpstream.GaussianReferenceNorm
import MumfordUpstream.QuaternionPrimitiveHermitianGramIsometry

/-! The exact rational Hermitian comparison for the conductor-seven
cubic and the actual Gaussian reference curve. -/

namespace Mumford.QuaternionHodgeStructure

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexMultiplication.CM

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

private abbrev b := CoverType.gaussian
private abbrev K := PrimitiveDeckField b
private abbrev θ := primitiveDeckImaginary b
private abbrev p := gaussianReferenceBranch
private abbrev hp := gaussianReferenceBranch_injective
private abbrev ζ := positivePrimitiveDeckRoot b
private abbrev hζ := (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one
private abbrev V := (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range

variable {F E : Type}
  [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [IsScalarTower ℚ F E]
  [Algebra K ℂ] [IsScalarTower ℚ K ℂ] [Algebra K E] [IsScalarTower ℚ K E] [FiniteDimensional K E]

private theorem positive_seventh_root_unique {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxRoot : x^3 + x^2 - 2*x - 1 = 0) (hyRoot : y^3 + y^2 - 2*y - 1 = 0) : x = y := by
  have above_one {u : ℝ} (hu : 0 < u) (hRoot : u^3 + u^2 - 2*u - 1 = 0) : 1 < u := by
    by_contra! h
    have h₂ : u^2 ≤ u := by
      nlinarith [mul_nonneg hu.le (sub_nonneg.mpr h)]
    have h₃ : u^3 ≤ u^2 := by
      simpa only [pow_succ,pow_one,pow_zero,one_mul] using mul_le_mul_of_nonneg_right h₂ hu.le
    linarith
  have hCoeff : 0 < x^2 + x*y + y^2 + x + y - 2 := by
    nlinarith [sq_nonneg x,sq_nonneg y,mul_pos hx hy,above_one hx hxRoot,above_one hy hyRoot]
  have hProd : (x-y)*(x^2 + x*y + y^2 + x + y - 2) = 0 := by
    linear_combination hxRoot - hyRoot
  exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right hCoeff.ne')

/-- The conductor-seven generator selects the unique real split
embedding of the quaternion presentation with that parameter. -/
theorem exists_positive_seventh_embedding (μ : F) (e : Basis (Fin 3) ℚ F)
    (he : ∀ j, e j = μ ^ j.val) (hμ : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0)
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) :
    ∃ i, 0 < (labels i μ).re ∧ ∀ j, j ≠ i → (labels j μ).re < 0 := by
  let x (i : Fin 3) := (labels i μ).re
  have hX (i : Fin 3) : (x i : ℂ) = labels i μ := by
    have hreal := NumberField.IsTotallyReal.complexEmbedding_isReal (labels i).toRingHom
    have him := congrArg Complex.im (RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hreal) μ)
    change -(labels i μ).im = (labels i μ).im at him
    apply Complex.ext
    · simp [x]
    · simp only [Complex.ofReal_im]
      linarith
  have hRoot (i : Fin 3) : x i ^ 3 + x i ^ 2 - 2 * x i - 1 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    rw [hX]
    have h := congrArg (labels i) hμ
    simpa only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_one,map_zero] using h
  have hNZ (i : Fin 3) : x i ≠ 0 := by
    intro h
    have h₀ := hRoot i
    rw [h] at h₀
    norm_num at h₀
  have hInjective : Function.Injective x := by
    intro i j hij
    apply labels.injective
    have hμeq : labels i μ = labels j μ := (hX i).symm.trans (hij ▸ hX j)
    have hLin : (labels i).toLinearMap = (labels j).toLinearMap := by
      apply e.ext
      intro k
      change labels i (e k) = labels j (e k)
      rw [he,map_pow,map_pow,hμeq]
    exact AlgHom.ext fun y => DFunLike.congr_fun hLin y
  have hprod : ∏ i, x i = 1 := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hX]
    calc
      _ = ∏ φ : F →ₐ[ℚ] ℂ, φ μ := Equiv.prod_comp labels (fun φ => φ μ)
      _ = 1 := by
        rw [← Algebra.norm_eq_prod_embeddings (K := ℚ) (E := ℂ),
          Mumford.SevenGaussianGram.norm_seventh_cubic_eq_one μ e he hμ,map_one]
  obtain ⟨i,hi⟩ : ∃ i, 0 < x i := by
    by_contra! h
    have hneg (i : Fin 3) : x i < 0 := lt_of_le_of_ne (h i) (hNZ i)
    have h₀ := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (hneg 0) (hneg 1)) (hneg 2)
    rw [Fin.prod_univ_three] at hprod
    linarith
  refine ⟨i,hi,fun j hj => lt_of_le_of_ne (le_of_not_gt ?_) (hNZ j)⟩
  intro hp
  exact hj (hInjective (positive_seventh_root_unique hp hi (hRoot j) (hRoot i)))

/-- Exchange the two trace weights and rescale the second coordinate. -/
private def traceWeightSwitch (u : E) (hu : u ≠ 0) : (E × E) ≃ₗ[K] (E × E) where
  toFun x := (x.2,u⁻¹*x.1)
  invFun y := (u*y.2,y.1)
  left_inv x := by
    change (u*(u⁻¹*x.1),x.2) = x
    exact Prod.ext (by rw [← mul_assoc,mul_inv_cancel₀ hu,one_mul]) rfl
  right_inv y := by
    change (y.1,u⁻¹*(u*y.2)) = y
    exact Prod.ext rfl (by rw [← mul_assoc,inv_mul_cancel₀ hu,one_mul])
  map_add' x y := Prod.ext rfl (by simp [mul_add])
  map_smul' a x := Prod.ext rfl (by simp [Algebra.smul_def]; ring)

/-- For the cubic with generator of polynomial `X³ + X² - 2 X - 1`,
both scales used for the two components of the marked period admit the
same rational comparison with the actual Gaussian reference curve. -/
theorem markedAuxiliaryHermitian_isometry_of_seventh_cubic_with_scale
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hLabels : ∀ i x, τ i (algebraMap F E x) = labels i x)
    (m : MarkedPeriod E) (hE : finrank K E = 3)
    (μ : F) (e : Basis (Fin 3) ℚ F) (he : ∀ j, e j = μ ^ j.val)
    (hμ : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0)
    (ν : K) (hν : ν = θ ∨ ν = -θ) (t : F) (hScale : t = -1 ∨ t = μ)
    (hξ : m.ξ = algebraMap K E ν * algebraMap F E t)
    (hη : m.η = -(algebraMap F E μ * m.ξ)) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ g : (E × E) ≃ₗ[K] V, ∀ x y,
      compactPrimitiveHermitian b p hp ζ hζ (g x) (g y) =
        algebraMap ℚ K c * markedAuxiliaryHermitian b m x y := by
  classical
  let k := algebraMap ℚ K
  let f : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let e₀ := extendedCubicBasis τ labels hLabels e hE
  have hμ₀ : μ ≠ 0 := by
    intro h
    rw [h] at hμ
    norm_num at hμ
  let J : (E × E) ≃ₗ[K] (E × E) :=
    if t = -1 then LinearEquiv.refl K _ else
      traceWeightSwitch (algebraMap F E μ) ((map_ne_zero (algebraMap F E)).mpr hμ₀)
  let eJ := (e₀.prod e₀).map J
  let eA := eJ.reindex f
  let A := markedAuxiliaryHermitianGram b m eA
  let C := k.mapMatrix Mumford.SevenGaussianGram.cubicTraceMatrix
  have hθ : θ * θ = -1 := by
    simpa only [pow_two,primitiveDeckImaginarySquare,map_neg,map_one] using primitiveDeckImaginary_sq b
  have hθNorm : -(2 * θ) * θ = 2 := by
    rw [neg_mul,mul_assoc,hθ,mul_neg_one,neg_neg]
  obtain ⟨d,hd,hNorm⟩ : ∃ d : ℚ, d ≠ 0 ∧ -(2 * θ) * ν = k d := by
    rcases hν with h | h
    · exact ⟨2,two_ne_zero,by rw [h,hθNorm]; exact (map_ofNat k 2).symm⟩
    · exact ⟨-2,neg_ne_zero.mpr two_ne_zero,by rw [h,mul_neg,hθNorm,map_neg,map_ofNat]⟩
  have hTrace := Mumford.SevenGaussianGram.binaryTraceMatrix_of_seventh_cubic μ e he hμ
  let ι := algebraMap F E
  let emb (x : F × F) : E × E := (ι x.1, ι x.2)
  have hEntry (x y : F × F) : markedAuxiliaryHermitian b m (J (emb x)) (J (emb y)) =
      k d * k (Algebra.trace ℚ F ((-1) * x.1 * y.1 + (-(1 : F) * -μ) * x.2 * y.2)) := by
    by_cases ht : t = -1
    · have hJ : J = LinearEquiv.refl K (E × E) := ite_eq_left ht
      rw [hJ, LinearEquiv.refl_apply, LinearEquiv.refl_apply]
      have h := markedAuxiliaryHermitian_cubic_entries b τ labels hLabels m ν t μ hξ hη x y
      rw [ht] at h
      change markedAuxiliaryHermitian b m (emb x) (emb y) =
        (-(2 * θ) * ν) * k (Algebra.trace ℚ F ((-1) * x.1 * y.1 + (-(1 : F) * -μ) * x.2 * y.2)) at h
      rwa [hNorm] at h
    · have htμ : t = μ := hScale.resolve_left ht
      have hJ : J = traceWeightSwitch (ι μ) ((map_ne_zero ι).mpr hμ₀) := ite_eq_right ht
      have hemb (v : F × F) : J (emb v) = emb (v.2,μ⁻¹*v.1) := by
        rw [hJ]
        change (ι v.2, (ι μ)⁻¹ * ι v.1) = (ι v.2,ι (μ⁻¹*v.1))
        rw [map_mul, map_inv₀]
      rw [hemb,hemb]
      have h := markedAuxiliaryHermitian_cubic_entries b τ labels hLabels m ν t μ hξ hη
        (x.2,μ⁻¹*x.1) (y.2,μ⁻¹*y.1)
      rw [htμ] at h
      change markedAuxiliaryHermitian b m (emb (x.2,μ⁻¹*x.1)) (emb (y.2,μ⁻¹*y.1)) =
        (-(2 * θ) * ν) * k (Algebra.trace ℚ F
          (μ*x.2*y.2 + (μ * -μ)*(μ⁻¹*x.1)*(μ⁻¹*y.1))) at h
      rw [hNorm] at h
      have hCoeff : μ*x.2*y.2 + (μ * -μ)*(μ⁻¹*x.1)*(μ⁻¹*y.1) =
          (-1) * x.1 * y.1 + (-(1 : F) * -μ) * x.2 * y.2 := by
        field_simp
        ring
      rwa [hCoeff] at h
  have hAJ : markedAuxiliaryHermitianGram b m eJ =
      k d • k.mapMatrix (Mumford.TraceNorm.binaryTraceMatrix e (-1) μ) := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simpa [eJ,e₀,markedAuxiliaryHermitianGram,Mumford.TraceNorm.binaryTraceMatrix,
        Mumford.TraceNorm.weightedTraceMatrix,emb,ι,Basis.prod_apply,extendedCubicBasis_apply,mul_comm] using
        hEntry (e j,0) (e i,0)
    · simpa [eJ,e₀,markedAuxiliaryHermitianGram,Mumford.TraceNorm.binaryTraceMatrix,
        emb,ι,Basis.prod_apply,extendedCubicBasis_apply] using hEntry (0,e j) (e i,0)
    · simpa [eJ,e₀,markedAuxiliaryHermitianGram,Mumford.TraceNorm.binaryTraceMatrix,
        emb,ι,Basis.prod_apply,extendedCubicBasis_apply] using hEntry (e j,0) (0,e i)
    · simpa [eJ,e₀,markedAuxiliaryHermitianGram,Mumford.TraceNorm.binaryTraceMatrix,
        Mumford.TraceNorm.weightedTraceMatrix,emb,ι,Basis.prod_apply,extendedCubicBasis_apply,
        mul_assoc,mul_left_comm,mul_comm] using
        hEntry (0,e j) (0,e i)
  have hA : A = k d • C := by
    apply Matrix.ext
    intro i j
    have ha := congrArg (fun M => M (f.symm i) (f.symm j)) hAJ
    have ha' : A i j = k d * k ((Mumford.TraceNorm.binaryTraceMatrix e (-1) μ) (f.symm i) (f.symm j)) := by
      simpa only [A,eA,markedAuxiliaryHermitianGram,Matrix.of_apply,Module.Basis.reindex_apply,
        Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,Matrix.map_apply,k] using ha
    have hb : (Mumford.TraceNorm.binaryTraceMatrix e (-1) μ) (f.symm i) (f.symm j) =
        Mumford.SevenGaussianGram.cubicTraceMatrix i j := congrArg (fun M => M i j) hTrace
    exact ha'.trans (congrArg (fun q => k d * k q) hb)
  obtain ⟨v,s,hs,hB,hDiag,hNear,hFar⟩ := exists_gaussianReferencePrimitiveBandedGram
  let B := compactPrimitiveHermitianGram b p hp ζ hζ v
  obtain ⟨D,hD,hDGram⟩ := Mumford.SevenGaussianGram.exists_normalized_interval_congruence
    (k s • B) hB hDiag hNear hFar
  obtain ⟨P,hP,hPGram⟩ := Mumford.SevenGaussianGram.exists_trace_interval_congruence
    θ hθ (primitiveDeckImaginary_conjugation b)
  let U := D * P
  have hU : U.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hD hP
  have hUC : Uᴴ * (k s • B) * U = C := by
    calc
      _ = Pᴴ * (Dᴴ * (k s • B) * D) * P := by simp only [U,Matrix.conjTranspose_mul,mul_assoc]
      _ = C := by rw [hDGram]; exact hPGram
  let c := s⁻¹ / d
  have hc : c ≠ 0 := div_ne_zero (inv_ne_zero hs) hd
  have hs' : k s ≠ 0 := (map_ne_zero k).mpr hs
  have hd' : k d ≠ 0 := (map_ne_zero k).mpr hd
  have hUGram : Uᴴ * B * U = k c • A := by
    calc
      _ = (k s)⁻¹ • (Uᴴ * (k s • B) * U) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ hs']
      _ = (k s)⁻¹ • C := by rw [hUC]
      _ = k c • A := by
        rw [hA,smul_smul]
        congr 1
        dsimp only [c]
        rw [map_div₀,map_inv₀,div_mul_cancel₀ _ hd']
  exact ⟨c,hc,markedAuxiliaryHermitian_isometry_of_gram b m p hp ζ hζ
    ((τ 0).restrictScalars ℚ) eA v c U hU hUGram⟩

/-- The original formulation at scale minus one. -/
theorem markedAuxiliaryHermitian_isometry_of_seventh_cubic
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hLabels : ∀ i x, τ i (algebraMap F E x) = labels i x)
    (m : MarkedPeriod E) (hE : finrank K E = 3)
    (μ : F) (e : Basis (Fin 3) ℚ F) (he : ∀ j, e j = μ ^ j.val)
    (hμ : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0)
    (hξ : m.ξ = algebraMap K E θ * algebraMap F E (-1))
    (hη : m.η = -(algebraMap F E μ * m.ξ)) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ g : (E × E) ≃ₗ[K] V, ∀ x y,
      compactPrimitiveHermitian b p hp ζ hζ (g x) (g y) =
        algebraMap ℚ K c * markedAuxiliaryHermitian b m x y :=
  markedAuxiliaryHermitian_isometry_of_seventh_cubic_with_scale
    τ labels hLabels m hE μ e he hμ θ (Or.inl rfl) (-1) (Or.inl rfl) hξ hη

#print axioms markedAuxiliaryHermitian_isometry_of_seventh_cubic_with_scale
#print axioms markedAuxiliaryHermitian_isometry_of_seventh_cubic
#print axioms exists_positive_seventh_embedding

end
end Mumford.QuaternionHodgeStructure
