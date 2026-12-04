import Mumford.CubicIncidenceCoordinates
import Mathlib.RingTheory.AdjoinRoot

/-!
# The Gaussian fixed fiber and the finite cubic chart at the witness

The equations agree after a specified invertible rescaling of the covering
coordinate. This gives an isomorphism of their quadratic coordinate algebras
over the common field of base coordinates. The incidence coordinates are
scaled by `30`, as in `CubicIncidenceCoordinates`.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

abbrev SquareRootAlgebra (a : K) := AdjoinRoot (X ^ 2 - C a)

abbrev coveringRoot (a : K) : SquareRootAlgebra a := AdjoinRoot.root (X ^ 2 - C a)

theorem coveringRoot_sq (a : K) :
    coveringRoot a ^ 2 = algebraMap K (SquareRootAlgebra a) a := by
  let p : K[X] := X ^ 2 - C a
  have h : AdjoinRoot.mk p (X ^ 2 - C a) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

private def squareRootScaleHom (a b μ : K) (h : a = μ ^ 2 * b) :
    SquareRootAlgebra a →ₐ[K] SquareRootAlgebra b :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId K _) (algebraMap K _ μ * coveringRoot b) (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    change (algebraMap K (SquareRootAlgebra b) μ * coveringRoot b) ^ 2 - algebraMap K _ a = 0
    rw [mul_pow, coveringRoot_sq, h, map_mul, map_pow, sub_self])

private theorem squareRootScaleHom_root (a b μ : K) (h : a = μ ^ 2 * b) :
    squareRootScaleHom a b μ h (coveringRoot a) = algebraMap K _ μ * coveringRoot b := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem scale_inverse_relation {a b μ : K} (hμ : μ ≠ 0) (h : a = μ ^ 2 * b) :
    b = μ⁻¹ ^ 2 * a := by
  calc
    b = (μ⁻¹ * μ) ^ 2 * b := by rw [inv_mul_cancel₀ hμ, one_pow, one_mul]
    _ = _ := by rw [h, mul_pow]; ring

/-- Rescaling the root by `μ` identifies the quadratic algebras, with inverse
given by rescaling by `μ⁻¹`. -/
def squareRootScaleEquiv (a b μ : K) (hμ : μ ≠ 0) (h : a = μ ^ 2 * b) :
    SquareRootAlgebra a ≃ₐ[K] SquareRootAlgebra b := by
  let forward := squareRootScaleHom a b μ h
  let backward := squareRootScaleHom b a μ⁻¹ (scale_inverse_relation hμ h)
  refine AlgEquiv.ofAlgHom forward backward ?_ ?_
  · apply AdjoinRoot.algHom_ext
    simp only [forward, backward, AlgHom.comp_apply, squareRootScaleHom_root, map_mul,
      AlgHom.commutes, AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hμ, map_one, one_mul]
  · apply AdjoinRoot.algHom_ext
    simp only [forward, backward, AlgHom.comp_apply, squareRootScaleHom_root, map_mul,
      AlgHom.commutes, AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hμ, map_one, one_mul]

theorem squareRootScaleEquiv_root (a b μ : K) (hμ : μ ≠ 0) (h : a = μ ^ 2 * b) :
    squareRootScaleEquiv a b μ hμ h (coveringRoot a) = algebraMap K _ μ * coveringRoot b :=
  squareRootScaleHom_root a b μ h

theorem squareRootScaleEquiv_symm_root (a b μ : K) (hμ : μ ≠ 0) (h : a = μ ^ 2 * b) :
    (squareRootScaleEquiv a b μ hμ h).symm (coveringRoot b) = algebraMap K _ μ⁻¹ * coveringRoot a :=
  squareRootScaleHom_root b a μ⁻¹ (scale_inverse_relation hμ h)

def rootNegation (a : K) : SquareRootAlgebra a ≃ₐ[K] SquareRootAlgebra a :=
  squareRootScaleEquiv a a (-1) (by simp) (by ring)

theorem rootNegation_root (a : K) : rootNegation a (coveringRoot a) = -coveringRoot a := by
  rw [rootNegation, squareRootScaleEquiv_root, map_neg, map_one, neg_one_mul]

theorem squareRootScaleEquiv_commutes_negation (a b μ : K) (hμ : μ ≠ 0) (h : a = μ ^ 2 * b) :
    (squareRootScaleEquiv a b μ hμ h).toAlgHom.comp (rootNegation a).toAlgHom =
      (rootNegation b).toAlgHom.comp (squareRootScaleEquiv a b μ hμ h).toAlgHom := by
  apply AdjoinRoot.algHom_ext
  change squareRootScaleEquiv a b μ hμ h (rootNegation a (coveringRoot a)) =
    rootNegation b (squareRootScaleEquiv a b μ hμ h (coveringRoot a))
  rw [rootNegation_root, map_neg, squareRootScaleEquiv_root, map_mul, rootNegation_root]
  rw [(rootNegation b).commutes μ, mul_neg]

/-- The right side of the original Weierstrass equation after imposing
`X_W = c P₄ s²(s-1)`. -/
def gaussianFixedRadicand (P Q s c : K) : K :=
  let x := c * P * s ^ 2 * (s - 1)
  x ^ 3 + P * Q * s ^ 3 * (s - 1) ^ 3 * x

theorem gaussianFixedRadicand_factor (P Q s c : K) :
    gaussianFixedRadicand P Q s c =
      (P * s ^ 2 * (s - 1)) ^ 2 * (c * s * (s - 1) * (c ^ 2 * P * s + Q * (s - 1))) := by
  unfold gaussianFixedRadicand
  ring

/-- The actual witness coefficient in the finite cubic chart `e=1`, `X=s`. -/
def witnessCubicRadicand (h b f s : K) : K := -scaledCubicEquation h 1 b f s 0 / 150

def witnessIncidenceCoordinates {R : Type*} [CommRing R] (h b f s : R) : Fin 4 → R :=
  incidenceCoordinates s ![h, b, 1, f]

private theorem witnessBlock_map {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S)
    (block : Fin 4 → IncidenceIndex) (h b f s : R) :
    i (incidenceProduct block (witnessIncidenceCoordinates h b f s)) =
      incidenceProduct block (witnessIncidenceCoordinates (i h) (i b) (i f) (i s)) := by
  simp only [incidenceProduct, witnessIncidence, map_prod, map_sum, map_mul, map_intCast]
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  fin_cases j <;> simp [witnessIncidenceCoordinates, incidenceCoordinates, map_ofNat]

/-- The scaling from the finite cubic coordinate to `Y_W`. The factor `900`
comes from scaling the incidence coordinates by `30`. -/
def witnessGaussScale (h b f s r : K) : K :=
  let P := incidenceProduct Sum.inl (witnessIncidenceCoordinates h b f s)
  900 * r * P * s ^ 3 * (s - 1) ^ 2

variable [CharZero K]

theorem scaledFiniteChart_eq (h b f s z : K) :
    scaledCubicEquation h 1 b f s z = 150 * (z ^ 2 - witnessCubicRadicand h b f s) := by
  have hsum : scaledCubicEquation h 1 b f s z =
      150 * z ^ 2 + scaledCubicEquation h 1 b f s 0 := by simp [scaledCubicEquation]; ring
  rw [hsum, witnessCubicRadicand]
  ring

/-- Exact relation with the checked cubic at `λ=8` over the field containing
the common parameter and the chosen square root of `c`. -/
theorem gaussianFixedRadicand_witness (h b f s c r : K) (hc : c ^ 2 = 8) (hr : r ^ 2 = c) :
    let y := witnessIncidenceCoordinates h b f s
    gaussianFixedRadicand (incidenceProduct Sum.inl y) (incidenceProduct Sum.inr y) s c =
      witnessGaussScale h b f s r ^ 2 * witnessCubicRadicand h b f s := by
  let y := witnessIncidenceCoordinates h b f s
  let P := incidenceProduct Sum.inl y
  let Q := incidenceProduct Sum.inr y
  change gaussianFixedRadicand P Q s c = _
  have hpencil : incidencePencilEquation s y =
      -5400 * s * (s - 1) * scaledCubicEquation h 1 b f s 0 := by
    simpa only [y, witnessIncidenceCoordinates, mul_one] using
      (incidencePencilEquation_pullback s h (1 : K) b f)
  have hcoef : c ^ 2 * P * s + Q * (s - 1) = incidencePencilEquation s y := by
    rw [hc]
    simp only [incidencePencilEquation, P, Q]
    ring
  rw [gaussianFixedRadicand_factor, hcoef, hpencil]
  change _ = (900 * r * P * s ^ 3 * (s - 1) ^ 2) ^ 2 * witnessCubicRadicand h b f s
  rw [← hr, witnessCubicRadicand]
  ring

private theorem witnessGaussScale_ne_zero (h b f s c r : K) (hs : s ≠ 0) (hs1 : s ≠ 1)
    (hP : incidenceProduct Sum.inl (witnessIncidenceCoordinates h b f s) ≠ 0)
    (hc : c ^ 2 = 8) (hr : r ^ 2 = c) : witnessGaussScale h b f s r ≠ 0 := by
  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide)] at hr
    norm_num [← hr] at hc
  simp [witnessGaussScale, hr0, hP, hs, sub_ne_zero.mpr hs1]

theorem gaussianFixedEquation_iff_witnessCubic (h b f s c r z : K) (hs : s ≠ 0) (hs1 : s ≠ 1)
    (hP : incidenceProduct Sum.inl (witnessIncidenceCoordinates h b f s) ≠ 0)
    (hc : c ^ 2 = 8) (hr : r ^ 2 = c) :
    let y := witnessIncidenceCoordinates h b f s
    (witnessGaussScale h b f s r * z) ^ 2 =
        gaussianFixedRadicand (incidenceProduct Sum.inl y) (incidenceProduct Sum.inr y) s c ↔
      scaledCubicEquation h 1 b f s z = 0 := by
  dsimp only
  have hscale := witnessGaussScale_ne_zero h b f s c r hs hs1 hP hc hr
  have h150 : (150 : K) ≠ 0 := by norm_num
  rw [mul_pow, gaussianFixedRadicand_witness h b f s c r hc hr, scaledFiniteChart_eq,
    mul_eq_zero, or_iff_right h150, sub_eq_zero]
  exact ⟨mul_left_cancel₀ (pow_ne_zero _ hscale),
    congrArg (fun z => witnessGaussScale h b f s r ^ 2 * z)⟩

def gaussianToWitnessCubic (h b f s c r : K) (hs : s ≠ 0) (hs1 : s ≠ 1)
    (hP : incidenceProduct Sum.inl (witnessIncidenceCoordinates h b f s) ≠ 0)
    (hc : c ^ 2 = 8) (hr : r ^ 2 = c) :
    let y := witnessIncidenceCoordinates h b f s
    SquareRootAlgebra (gaussianFixedRadicand (incidenceProduct Sum.inl y)
      (incidenceProduct Sum.inr y) s c) ≃ₐ[K] SquareRootAlgebra (witnessCubicRadicand h b f s) :=
  squareRootScaleEquiv _ _ (witnessGaussScale h b f s r)
    (witnessGaussScale_ne_zero h b f s c r hs hs1 hP hc hr)
    (gaussianFixedRadicand_witness h b f s c r hc hr)

theorem gaussianToWitnessCubic_root (h b f s c r : K) (hs : s ≠ 0) (hs1 : s ≠ 1)
    (hP : incidenceProduct Sum.inl (witnessIncidenceCoordinates h b f s) ≠ 0)
    (hc : c ^ 2 = 8) (hr : r ^ 2 = c) :
    gaussianToWitnessCubic h b f s c r hs hs1 hP hc hr (coveringRoot _) =
      algebraMap K _ (witnessGaussScale h b f s r) * coveringRoot (witnessCubicRadicand h b f s) :=
  squareRootScaleEquiv_root _ _ _ _ _

section GenericBase

abbrev WitnessBaseRing (K : Type*) [Field K] := MvPolynomial (Fin 4) K

abbrev WitnessBaseField (K : Type*) [Field K] := FractionRing (WitnessBaseRing K)

def witnessBaseVariable (K : Type*) [Field K] (j : Fin 4) : WitnessBaseField K :=
  algebraMap (WitnessBaseRing K) _ (MvPolynomial.X j)

def genericCubicPolynomial (K : Type*) [Field K] : WitnessBaseRing K :=
  MvPolynomial.C (150 : K)⁻¹ *
    -scaledCubicEquation (MvPolynomial.X 0) 1 (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) 0

theorem genericCubicPolynomial_map :
    algebraMap (WitnessBaseRing K) (WitnessBaseField K) (genericCubicPolynomial K) =
      witnessCubicRadicand (witnessBaseVariable K 0) (witnessBaseVariable K 1)
        (witnessBaseVariable K 2) (witnessBaseVariable K 3) := by
  simp only [genericCubicPolynomial, witnessCubicRadicand, scaledCubicEquation, map_mul, map_neg,
    map_sub, map_add, map_ofNat, map_one, map_zero, map_pow, witnessBaseVariable]
  have hC : algebraMap (WitnessBaseRing K) (WitnessBaseField K) (MvPolynomial.C (150 : K)⁻¹) =
      (150 : WitnessBaseField K)⁻¹ := by
    change algebraMap (WitnessBaseRing K) (WitnessBaseField K)
      (algebraMap K (WitnessBaseRing K) ((150 : K)⁻¹)) = _
    rw [← IsScalarTower.algebraMap_apply K (WitnessBaseRing K) (WitnessBaseField K), map_inv₀, map_ofNat]
  rw [hC]
  ring

/-- Specialize `h=b=0`, `f=1` and leave `s` as the univariate variable. -/
def witnessCurveSpecialization (K : Type*) [Field K] : WitnessBaseRing K →+* K[X] :=
  MvPolynomial.eval₂Hom C ![0, 0, 1, X]

theorem genericCubicPolynomial_specialization :
    witnessCurveSpecialization K (genericCubicPolynomial K) =
      C (-175 / 3 : K) * (X + C 4) * (X + C 3) := by
  simp only [genericCubicPolynomial, witnessCurveSpecialization, scaledCubicEquation, map_mul,
    map_neg, map_sub, map_add, map_ofNat, map_one, map_zero, map_pow, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X']
  simp only [Matrix.cons_val]
  have hC : (C (150 : K)⁻¹ : K[X]) * (-8750) = C (-175 / 3 : K) := by
    rw [show (-8750 : K[X]) = C (-8750 : K) by simp only [map_neg, map_ofNat], ← C_mul]
    congr 1
    norm_num
  rw [← hC]
  ring

theorem genericCubicPolynomial_not_square (p : WitnessBaseRing K) : p ^ 2 ≠ genericCubicPolynomial K := by
  intro hs
  have he := congrArg (witnessCurveSpecialization K) hs
  rw [map_pow, genericCubicPolynomial_specialization] at he
  let q := witnessCurveSpecialization K p
  change q ^ 2 = C (-175 / 3 : K) * (X + C 4) * (X + C 3) at he
  have h0 : q.eval (-4) = 0 := by
    have h := congrArg (fun a : K[X] => a.eval (-4)) he
    simpa using h
  have h := congrArg (fun a : K[X] => a.derivative.eval (-4)) he
  norm_num [Polynomial.derivative_sq, Polynomial.derivative_mul, h0] at h

/-- The quadratic at the generic point of the finite cubic chart is a field polynomial. -/
theorem genericCubic_irreducible :
    Irreducible (X ^ 2 - C (witnessCubicRadicand (witnessBaseVariable K 0) (witnessBaseVariable K 1)
      (witnessBaseVariable K 2) (witnessBaseVariable K 3))) := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro u hu
  have hi : IsIntegral (WitnessBaseRing K) (u ^ 2) := by
    rw [hu, ← genericCubicPolynomial_map]
    exact isIntegral_algebraMap
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := WitnessBaseRing K) (by decide : 0 < 2) hi
  apply genericCubicPolynomial_not_square p
  apply IsFractionRing.injective (WitnessBaseRing K) (WitnessBaseField K)
  rw [map_pow, hp, hu, genericCubicPolynomial_map]

private theorem genericWitness_units :
    let h := witnessBaseVariable K 0
    let b := witnessBaseVariable K 1
    let f := witnessBaseVariable K 2
    let s := witnessBaseVariable K 3
    let y := witnessIncidenceCoordinates h b f s
    s ≠ 0 ∧ s ≠ 1 ∧ incidenceProduct Sum.inl y ≠ 0 ∧ incidenceProduct Sum.inr y ≠ 0 := by
  let A := algebraMap (WitnessBaseRing K) (WitnessBaseField K)
  let w : Fin 4 → K := ![1, 1, 1, 2]
  have hinj : Function.Injective A := IsFractionRing.injective _ _
  dsimp only [witnessBaseVariable]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    have hv : (MvPolynomial.X 3 : WitnessBaseRing K) ≠ 0 := by simp
    exact hv (hinj (hs.trans (map_zero A).symm))
  · intro hs
    have hs' : (MvPolynomial.X 3 : WitnessBaseRing K) = 1 := hinj (hs.trans (map_one A).symm)
    have he := congrArg (MvPolynomial.eval w) hs'
    norm_num [w] at he
  · rw [← witnessBlock_map A]
    intro hp
    have he := congrArg (MvPolynomial.eval w) (hinj (hp.trans (map_zero A).symm))
    rw [witnessBlock_map, map_zero] at he
    norm_num [w, incidenceProduct, witnessIncidenceCoordinates, incidenceCoordinates, Fin.prod_univ_succ] at he
  · rw [← witnessBlock_map A]
    intro hq
    have he := congrArg (MvPolynomial.eval w) (hinj (hq.trans (map_zero A).symm))
    rw [witnessBlock_map, map_zero] at he
    norm_num [w, incidenceProduct, witnessIncidenceCoordinates, incidenceCoordinates, witnessIncidence,
      incidenceRow, Fin.prod_univ_succ, Fin.sum_univ_succ] at he

/-- The original Gaussian radicand at the generic point of this base chart. -/
def genericGaussianRadicand (c : K) : WitnessBaseField K :=
  let v := witnessBaseVariable K
  let y := witnessIncidenceCoordinates (v 0) (v 1) (v 2) (v 3)
  gaussianFixedRadicand (incidenceProduct Sum.inl y) (incidenceProduct Sum.inr y) (v 3)
    (algebraMap K (WitnessBaseField K) c)

theorem genericGaussian_irreducible (c r : K) (hc : c ^ 2 = 8) (hr : r ^ 2 = c) :
    Irreducible (X ^ 2 - C (genericGaussianRadicand c)) := by
  let v := witnessBaseVariable K
  let F := WitnessBaseField K
  let i := algebraMap K F
  have hc' : (i c) ^ 2 = 8 := by rw [← map_pow, hc, map_ofNat]
  have hr' : (i r) ^ 2 = i c := by rw [← map_pow, hr]
  obtain ⟨hs, hs1, hP, _⟩ := genericWitness_units (K := K)
  have hμ := witnessGaussScale_ne_zero (v 0) (v 1) (v 2) (v 3) (i c) (i r) hs hs1 hP hc' hr'
  have hrel := gaussianFixedRadicand_witness (v 0) (v 1) (v 2) (v 3) (i c) (i r) hc' hr'
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro u hu
  apply (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).mp (genericCubic_irreducible (K := K))
    (u / witnessGaussScale (v 0) (v 1) (v 2) (v 3) (i r))
  rw [div_pow, div_eq_iff (pow_ne_zero _ hμ), hu, genericGaussianRadicand, hrel, mul_comm]

/-- The two quadratic function fields over the same transcendental base. -/
def genericGaussianToCubic (c r : K) (hc : c ^ 2 = 8) (hr : r ^ 2 = c) :
    SquareRootAlgebra (genericGaussianRadicand c) ≃ₐ[WitnessBaseField K]
      SquareRootAlgebra (witnessCubicRadicand (witnessBaseVariable K 0) (witnessBaseVariable K 1)
        (witnessBaseVariable K 2) (witnessBaseVariable K 3)) := by
  let v := witnessBaseVariable K
  let i := algebraMap K (WitnessBaseField K)
  obtain ⟨hs, hs1, hP, _⟩ := genericWitness_units (K := K)
  exact gaussianToWitnessCubic (v 0) (v 1) (v 2) (v 3) (i c) (i r) hs hs1 hP
    (by rw [← map_pow, hc, map_ofNat]) (by rw [← map_pow, hr])

end GenericBase

end

end Mumford.Cubic
