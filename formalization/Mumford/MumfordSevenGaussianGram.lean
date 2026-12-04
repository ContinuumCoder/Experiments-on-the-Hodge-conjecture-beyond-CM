import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Star.Rat
import Mumford.TraceNorm

/-! An explicit Gaussian Hermitian comparison for the real
cyclotomic cubic of conductor seven. -/

namespace Mumford.SevenGaussianGram

open Matrix

set_option backward.isDefEq.respectTransparency false

private abbrev GaussianAlgebra := QuadraticAlgebra ℚ (-1) 0
private abbrev M (R : Type*) := Matrix (Fin 6) (Fin 6) R
private abbrev g (a b : ℚ) : GaussianAlgebra := ⟨a,b⟩

/-- The trace form of the two coefficients `-1, μ` in the basis
`1, μ, μ²`, where `μ³ + μ² - 2 μ - 1 = 0`. -/
def cubicTraceMatrix : M ℚ :=
  !![-3,  1,  -5, 0,  0,   0;
      1, -5,   4, 0,  0,   0;
     -5,  4, -13, 0,  0,   0;
      0,  0,   0,-1,  5,  -4;
      0,  0,   0, 5, -4,  13;
      0,  0,   0,-4, 13, -16]

/-- The real tridiagonal matrix obtained by rescaling consecutive
Gaussian intervals to have norms `-1,-2,-4,-8,-16,-32`. -/
def intervalMatrix : M ℚ :=
  !![-1,-1, 0,  0,   0,   0;
     -1,-2,-2,  0,   0,   0;
      0,-2,-4, -4,   0,   0;
      0, 0,-4, -8,  -8,   0;
      0, 0, 0, -8, -16, -16;
      0, 0, 0,  0, -16, -32]

private def signature : M ℚ := Matrix.diagonal ![1,-1,-1,-1,-1,-1]

private def cubicChange : M GaussianAlgebra :=
  !![0, g (2/5) (-3/10),  g (13/30) (-7/10), g (2/15) (7/30),    0,    0;
     0, g (-1/10) (1/5), g (-3/70) (11/70), g (31/70) (4/35),   0,    0;
     0, g (-1/5) (2/5),  g (-8/35) (6/35),  g (1/35) (-2/35),  0,    0;
    g (-5/7) 0,       0,                 0,                 0,  1, g (-9/7) 0;
     1,               0,                 0,                 0,  0,    1;
    g (10/7) 0,       0,                 0,                 0,  0, g (11/7) 0]

private def intervalChange : M ℚ :=
  !![-3/2, 1,-1, 1/2,   -1,   1;
      3/2, 0, 1,-1/2,    1,  -1;
     -3/4, 0, 0, 1/4, -1/2, 1/2;
      1/4, 0, 0, 1/4,    0,   0;
        0, 0, 0,   0,  1/4,-1/4;
        0, 0, 0,   0,    0, 1/4]

set_option maxHeartbeats 1600000 in
private theorem cubic_computation :
    cubicChangeᴴ * (algebraMap ℚ GaussianAlgebra).mapMatrix cubicTraceMatrix * cubicChange =
      (algebraMap ℚ GaussianAlgebra).mapMatrix signature := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem intervals_computation :
    intervalChangeᴴ * intervalMatrix * intervalChange = signature := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [StarRing K]

private def gaussianMap (z : K) (hz : z * z = -1) : GaussianAlgebra →ₐ[ℚ] K :=
  QuadraticAlgebra.lift ⟨z, by simpa using hz⟩

private theorem rationalMap_star (x : ℚ) : star (algebraMap ℚ K x) = algebraMap ℚ K x := by
  have hx : algebraMap ℚ K x = (x : K) := map_ratCast (algebraMap ℚ K) x
  rw [hx,star_ratCast]

private theorem gaussianMap_star (z : K) (hz : z * z = -1) (hs : star z = -z)
    (x : GaussianAlgebra) : gaussianMap z hz (star x) = star (gaussianMap z hz x) := by
  change (star x).re • (1 : K) + (star x).im • z =
    star (x.re • (1 : K) + x.im • z)
  simp [Algebra.smul_def, hs]

private theorem mapConjTranspose {S T : Type*} [CommRing S] [CommRing T] [StarRing S] [StarRing T]
    (f : S →+* T) (hf : ∀ x, f (star x) = star (f x)) (P : M S) :
    f.mapMatrix Pᴴ = (f.mapMatrix P)ᴴ := by
  ext i j
  exact hf (P j i)

/-- The two literal matrices are congruent over any Gaussian coefficient
field. The certificate uses only the square and conjugation of the
chosen square root of `-1`. -/
theorem exists_trace_interval_congruence (z : K) (hz : z * z = -1) (hs : star z = -z) :
    ∃ P : M K, P.det ≠ 0 ∧
      Pᴴ * (algebraMap ℚ K).mapMatrix intervalMatrix * P =
        (algebraMap ℚ K).mapMatrix cubicTraceMatrix := by
  let f := (gaussianMap z hz).toRingHom
  let φ := algebraMap ℚ K
  let A := φ.mapMatrix cubicTraceMatrix
  let B := φ.mapMatrix intervalMatrix
  let J := φ.mapMatrix signature
  let U := f.mapMatrix cubicChange
  let V := φ.mapMatrix intervalChange
  have hMap (Q : M ℚ) : f.mapMatrix ((algebraMap ℚ GaussianAlgebra).mapMatrix Q) = φ.mapMatrix Q := by
    ext i j
    exact (gaussianMap z hz).commutes (Q i j)
  have hU : Uᴴ * A * U = J := by
    have h := congrArg f.mapMatrix cubic_computation
    rw [map_mul,map_mul,mapConjTranspose f (gaussianMap_star z hz hs),hMap,hMap] at h
    exact h
  have hV : Vᴴ * B * V = J := by
    have h := congrArg φ.mapMatrix intervals_computation
    have hφ (x : ℚ) : φ (star x) = star (φ x) := (rationalMap_star x).symm
    rw [map_mul,map_mul,mapConjTranspose φ hφ] at h
    exact h
  have hJ : J.det ≠ 0 := by
    have hJ₀ : signature.det ≠ 0 := by
      rw [signature,Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (by intro i _; fin_cases i <;> decide)
    rw [← RingHom.map_det]
    exact (map_ne_zero φ).mpr hJ₀
  have hNonzero (S C : M K) (h : Sᴴ * C * S = J) : S.det ≠ 0 := by
    intro he
    have hdet := congrArg Matrix.det h
    rw [Matrix.det_mul,he,mul_zero] at hdet
    exact hJ hdet.symm
  have hU₀ := hNonzero U A hU
  have hV₀ := hNonzero V B hV
  have hInv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU₀)
  have hAdj : (U⁻¹)ᴴ * Uᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose hInv
  refine ⟨V * U⁻¹, ?_, ?_⟩
  · have hI := congrArg Matrix.det hInv
    rw [Matrix.det_mul,Matrix.det_one] at hI
    rw [Matrix.det_mul]
    refine mul_ne_zero hV₀ (fun h => ?_)
    rw [h,mul_zero] at hI
    exact zero_ne_one hI
  · change (V * U⁻¹)ᴴ * B * (V * U⁻¹) = A
    calc
      _ = (U⁻¹)ᴴ * (Vᴴ * B * V) * U⁻¹ := by simp only [Matrix.conjTranspose_mul,mul_assoc]
      _ = (U⁻¹)ᴴ * (Uᴴ * A * U) * U⁻¹ := by rw [hV,hU]
      _ = ((U⁻¹)ᴴ * Uᴴ) * A * (U * U⁻¹) := by simp only [mul_assoc]
      _ = A := by rw [hAdj,hInv,one_mul,mul_one]

private theorem intervalMatrix_entry (i j : Fin 6) :
    intervalMatrix i j =
      if i = j ∨ j.val = i.val + 1 ∨ i.val = j.val + 1 then -(2 : ℚ) ^ min i.val j.val else 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Diagonal changes of basis remove the phases of the neighbouring
entries in the normalized Gaussian interval pairing. -/
theorem exists_normalized_interval_congruence (B : M K) (hB : B.IsHermitian)
    (hDiag : ∀ i, B i i = -1)
    (hNear : ∀ i j, j.val = i.val + 1 → B i j * B j i = 1 / 2)
    (hFar : ∀ i j, i.val + 1 < j.val ∨ j.val + 1 < i.val → B i j = 0) :
    ∃ D : M K, D.det ≠ 0 ∧ Dᴴ * B * D = (algebraMap ℚ K).mapMatrix intervalMatrix := by
  classical
  let q (i : ℕ) : K := if hi : i + 1 < 6 then B ⟨i,by omega⟩ ⟨i+1,hi⟩ else 1
  let d : ℕ → K := fun i => Nat.rec 1 (fun j a => -a / q j) i
  have hStar (i j : Fin 6) : star (B i j) = B j i := by
    have h := congrArg (fun C : M K => C j i) hB.eq
    exact h
  have hq (i : ℕ) (hi : i + 1 < 6) : star (q i) * q i = 1 / 2 := by
    dsimp only [q]
    rw [dif_pos hi,hStar,mul_comm]
    exact hNear _ _ rfl
  have hd (i : ℕ) (hi : i < 6) : star (d i) * d i = (2 : K)^i := by
    induction i with
    | zero => simp [d]
    | succ i ih =>
      change star (-d i / q i) * (-d i / q i) = (2 : K)^(i+1)
      rw [star_div₀,star_neg,div_mul_div_comm,neg_mul_neg,ih (by omega),hq i hi,pow_succ]
      ring
  have hd₀ (i : Fin 6) : d i.val ≠ 0 := by
    intro h
    have h' := hd i.val i.isLt
    rw [h,mul_zero] at h'
    exact (pow_ne_zero _ (two_ne_zero : (2 : K) ≠ 0)) h'.symm
  let D : M K := Matrix.diagonal (fun i : Fin 6 => d i.val)
  have hD : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd₀ i)
  have hDH : Dᴴ = Matrix.diagonal (fun i : Fin 6 => star (d i.val)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [D]
    · simp [D,Matrix.diagonal_apply_ne,h,Ne.symm h]
  have hUpper (i j : Fin 6) (hij : j.val = i.val+1) :
      star (d i.val) * B i j * d j.val = -(2 : K)^i.val := by
    have hi : i.val + 1 < 6 := hij ▸ j.isLt
    have hqEq : q i.val = B i j := by
      dsimp only [q]
      rw [dif_pos hi]
      exact congrArg (B i) (Fin.ext hij.symm)
    have hq₀ : B i j ≠ 0 := by
      have he := hq i.val hi
      rw [hqEq] at he
      intro h
      rw [h,mul_zero] at he
      exact (div_ne_zero one_ne_zero two_ne_zero) he.symm
    have hdNext : d j.val = -d i.val / B i j := by
      rw [hij]
      change -d i.val / q i.val = _
      rw [hqEq]
    rw [hdNext]
    calc
      _ = -(star (d i.val) * d i.val) := by field_simp
      _ = _ := by rw [hd i.val i.isLt]
  refine ⟨D,hD,?_⟩
  rw [hDH]
  apply Matrix.ext
  intro i j
  change ((Matrix.diagonal (fun a : Fin 6 => star (d a.val)) * B) *
    Matrix.diagonal (fun a : Fin 6 => d a.val)) i j = _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  change (star (d i.val) * B i j) * d j.val = algebraMap ℚ K (intervalMatrix i j)
  rw [intervalMatrix_entry]
  by_cases h : i = j
  · subst j
    simp only [true_or,ite_true,min_self,map_neg,map_pow,map_ofNat]
    rw [hDiag,mul_neg_one,neg_mul,hd i.val i.isLt]
  by_cases hij : j.val = i.val + 1
  · simp only [h,hij,or_true,true_or,ite_true,map_neg,map_pow,map_ofNat]
    rw [min_eq_left (by omega)]
    simpa only [hij] using hUpper i j hij
  by_cases hji : i.val = j.val + 1
  · simp only [h,hji,or_true,ite_true,map_neg,map_pow,map_ofNat]
    rw [min_eq_right (by omega)]
    have he := congrArg star (hUpper j i hji)
    simp only [star_mul,star_star,hStar,star_neg,star_pow,star_ofNat] at he
    simpa only [hji,mul_assoc,mul_comm,mul_left_comm] using he
  simp only [h,hij,hji,or_self,ite_false,map_zero]
  rw [hFar i j (by omega),mul_zero,zero_mul]

private def companion : Matrix (Fin 3) (Fin 3) ℚ := !![0,0,1;1,0,2;0,1,-1]
private def powerTraces : Fin 6 → ℚ := ![3,-1,5,-4,13,-16]

private theorem leftMulMatrix_eq_companion {F : Type*} [Field F] [Algebra ℚ F]
    (μ : F) (e : Module.Basis (Fin 3) ℚ F) (he : ∀ j, e j = μ ^ j.val)
    (hμ : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0) : Algebra.leftMulMatrix e μ = companion := by
  apply Matrix.ext
  intro i j
  rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply]
  change e.repr (μ * e j) i = companion i j
  fin_cases j
  · change e.repr (μ * e 0) i = companion i 0
    have h : μ * e 0 = e 1 := by simp [he]
    rw [h,Module.Basis.repr_self]
    fin_cases i <;> norm_num [companion,Finsupp.single_apply,Fin.ext_iff]
  · change e.repr (μ * e 1) i = companion i 1
    have h : μ * e 1 = e 2 := by simp [he,pow_two]
    rw [h,Module.Basis.repr_self]
    fin_cases i <;> norm_num [companion,Finsupp.single_apply,Fin.ext_iff]
  · change e.repr (μ * e 2) i = companion i 2
    have h : μ * e 2 = e 0 + (2 : ℚ) • e 1 - e 2 := by
      simp only [he, Fin.val_zero,Fin.val_one,pow_zero,pow_one]
      change μ * μ ^ 2 = 1 + (2 : ℚ) • μ - μ ^ 2
      rw [Algebra.smul_def,map_ofNat]
      linear_combination hμ
    rw [h,map_sub,map_add,map_smul]
    simp only [Module.Basis.repr_self]
    fin_cases i <;> norm_num [companion,Finsupp.single_apply,Finsupp.sub_apply,
      Finsupp.add_apply,Finsupp.smul_apply,Fin.ext_iff]

/-- The norm witness in the Gaussian coefficient field can be chosen to be one. -/
theorem norm_seventh_cubic_eq_one {F : Type*} [Field F] [Algebra ℚ F]
    (μ : F) (e : Module.Basis (Fin 3) ℚ F) (he : ∀ j, e j = μ ^ j.val)
    (hμ : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0) : Algebra.norm ℚ μ = 1 := by
  rw [Algebra.norm_eq_matrix_det e,leftMulMatrix_eq_companion μ e he hμ]
  decide +kernel

theorem seventh_cubic_generator_not_rational {F : Type*} [Field F] [Algebra ℚ F]
    (μ : F) (e : Module.Basis (Fin 3) ℚ F) (he : ∀ j, e j = μ ^ j.val) :
    μ ∉ Set.range (algebraMap ℚ F) := by
  rintro ⟨q,hq⟩
  have h : e 1 = q • e 0 := by
    simp only [he,Fin.val_one,Fin.val_zero,pow_one,pow_zero,Algebra.smul_def,mul_one,hq]
  have hc := congrArg (fun x => e.repr x 1) h
  rw [map_smul,Module.Basis.repr_self,Module.Basis.repr_self] at hc
  norm_num [Finsupp.single_apply,Fin.ext_iff] at hc

/-- The auxiliary matrix comes from the ordinary field trace on a
cubic field in its power basis. -/
theorem binaryTraceMatrix_of_seventh_cubic {F : Type*} [Field F] [Algebra ℚ F]
    (μ : F) (e : Module.Basis (Fin 3) ℚ F) (he : ∀ j, e j = μ ^ j.val)
    (hμ : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0) :
    (Mumford.TraceNorm.binaryTraceMatrix e (-1) μ).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm = cubicTraceMatrix := by
  have hMul := leftMulMatrix_eq_companion μ e he hμ
  have hTr (j : Fin 6) : Algebra.trace ℚ F (μ ^ j.val) = powerTraces j := by
    rw [Algebra.trace_eq_matrix_trace e,map_pow,hMul]
    fin_cases j <;> decide +kernel
  have hLeft (i j : Fin 3) :
      Mumford.TraceNorm.weightedTraceMatrix e (-1) i j =
        -powerTraces ⟨i.val + j.val, by omega⟩ := by
    change Algebra.trace ℚ F ((-1) * e i * e j) = _
    rw [he,he,neg_one_mul,neg_mul,← pow_add,map_neg]
    exact congrArg Neg.neg (hTr ⟨i.val + j.val,by omega⟩)
  have hRight (i j : Fin 3) :
      Mumford.TraceNorm.weightedTraceMatrix e ((-1) * -μ) i j =
        powerTraces ⟨i.val + j.val + 1, by omega⟩ := by
    change Algebra.trace ℚ F ((-1) * -μ * e i * e j) = _
    rw [he,he,neg_one_mul,neg_neg, mul_assoc,← pow_add,← pow_succ']
    exact hTr ⟨i.val + j.val + 1,by omega⟩
  apply Matrix.ext
  intro i j
  let f : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  obtain ⟨i,rfl⟩ := f.surjective i
  obtain ⟨j,rfl⟩ := f.surjective j
  change (Mumford.TraceNorm.binaryTraceMatrix e (-1) μ) (f.symm (f i)) (f.symm (f j)) =
    cubicTraceMatrix (f i) (f j)
  rw [f.symm_apply_apply,f.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · change Mumford.TraceNorm.weightedTraceMatrix e (-1) i j = _
    rw [hLeft]
    fin_cases i <;> fin_cases j <;> decide +kernel
  · change (0 : ℚ) = _
    fin_cases i <;> fin_cases j <;> decide +kernel
  · change (0 : ℚ) = _
    fin_cases i <;> fin_cases j <;> decide +kernel
  · change Mumford.TraceNorm.weightedTraceMatrix e ((-1) * -μ) i j = _
    rw [hRight]
    fin_cases i <;> fin_cases j <;> decide +kernel

#print axioms exists_trace_interval_congruence
#print axioms exists_normalized_interval_congruence
#print axioms binaryTraceMatrix_of_seventh_cubic
#print axioms norm_seventh_cubic_eq_one
#print axioms seventh_cubic_generator_not_rational

end
end Mumford.SevenGaussianGram
