import MumfordUpstream.GaussianReferenceIntervalPairing
import MumfordUpstream.GaussianIntervalDeterminant
import MumfordUpstream.CyclicPeriodPrimitiveUnitaryField

/-! The Hermitian determinant on the actual Gaussian reference curve,
computed from its six consecutive closed intervals. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev b := CoverType.gaussian
private abbrev p := gaussianReferenceBranch
private abbrev hp := gaussianReferenceBranch_injective
private abbrev ζ := positivePrimitiveDeckRoot b
private theorem hζ : ζ ^ b.coverDegree = 1 := (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one
private abbrev f := compactPeriodDeckPointMap b p hp ζ hζ
private abbrev u := gaussianReferenceRationalInterval
private abbrev D := (singularHomologyPushforward (R := ℚ) f 1).hom
private abbrev I := compactPeriodCurveIntersection b p hp
private abbrev m : ℚ := -(polarBoxOrientationScale : ℚ)

private theorem hm : m ≠ 0 :=
  neg_ne_zero.mpr (Int.cast_ne_zero.mpr polarBoxOrientationScale_ne_zero)

/-- The negatively signed determinant of the primitive cup form on the
fixed eight-point Gaussian cover is a quadratic norm. -/
theorem exists_gaussianReferencePrimitiveNorm :
    ∃ e : Basis (Fin 6) (PrimitiveDeckField b)
        (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range,
      NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ e) := by
  let K : Subfield ℂ := ⊤
  let z : K := ⟨ζ,Subfield.mem_top _⟩
  have hz : IsPrimitiveRoot z 4 :=
    (IsPrimitiveRoot.map_iff_of_injective (Subfield.subtype K).injective).mp
      (positivePrimitiveDeckRoot_isPrimitive b)
  have hSq : z^2 = -1 := by
    have h : (z^2)^2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
    exact (sq_eq_one_iff.mp h).resolve_left (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  exact gaussianPrimitiveNorm_of_intervalDeterminant p hp ζ hζ K z hz hSq
    (positivePrimitiveDeckRoot_isPrimitive b) u m hm (gaussianReferenceIntervalPairingMatrix_det K z hSq)

private theorem normalizeEntry {L : Type} [Field L] [CharZero L]
    (a z r : L) (ha : a ≠ 0) :
    (2 * a)⁻¹ * (r * (2 * z)) = (z / a) * r := by
  field_simp [ha]

private theorem normalizeNeighbouringProduct {L : Type} [Field L] [CharZero L]
    (a z r t : L) (ha : a ≠ 0) (hz : z^2 = -1) (h : r*t = -(a^2/2)) :
    (z/a*r)*(z/a*t) = 1/2 := by
  calc
    _ = z^2 / a^2 * (r*t) := by ring
    _ = _ := by rw [hz,h]; field_simp [ha]

set_option maxHeartbeats 5600000 in
/-- In the basis of consecutive compact interval classes, the actual
primitive Hermitian pairing has the normalized band and neighbouring
products of the Gaussian interval matrix. -/
theorem exists_gaussianReferencePrimitiveBandedGram :
    ∃ (e : Basis (Fin 6) (PrimitiveDeckField b)
          (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range) (c : ℚ), c ≠ 0 ∧
      let B := algebraMap ℚ (PrimitiveDeckField b) c • compactPrimitiveHermitianGram b p hp ζ hζ e
      Matrix.IsHermitian B ∧ (∀ i, B i i = -1) ∧
      (∀ i j, j.val = i.val + 1 → B i j * B j i = 1 / 2) ∧
      (∀ i j, i.val + 1 < j.val ∨ j.val + 1 < i.val → B i j = 0) := by
  let L : Subfield ℂ := ⊤
  let z : L := ⟨ζ,Subfield.mem_top _⟩
  have hz : IsPrimitiveRoot z 4 :=
    (IsPrimitiveRoot.map_iff_of_injective (Subfield.subtype L).injective).mp
      (positivePrimitiveDeckRoot_isPrimitive b)
  have hSq : z^2 = -1 := by
    have h : (z^2)^2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
    exact (sq_eq_one_iff.mp h).resolve_left (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hSq
    exact neg_ne_zero.mpr one_ne_zero hSq.symm
  let σ := (primitiveDeckFieldEmbedding b z hz).toRingHom
  let a := algebraMap ℚ L m
  have ha : a ≠ 0 := (map_ne_zero (algebraMap ℚ L)).mpr hm
  let R := compactPeriodIntervalPairingMatrix b p hp ζ hζ L z u
  have hR : R.det ≠ 0 := by
    rw [show R.det = a^6 / 8 from gaussianReferenceIntervalPairingMatrix_det L z hSq]
    exact div_ne_zero (pow_ne_zero _ ha) (by norm_num)
  obtain ⟨e,he,_⟩ := exists_compactPeriodIntervalBasis_of_det_ne_zero b p hp ζ hζ L z
    (positivePrimitiveDeckRoot_isPrimitive b) hz u hR
  have hREntry (i j : Fin 6) : R i j =
      (2 : L)⁻¹ * (algebraMap ℚ L (I (u i) (u j)) + z * algebraMap ℚ L (I (u i) (D (u j)))) :=
    gaussianIntervalPairingMatrix_apply p hp ζ hζ L z hSq u i j (gaussianReferenceInterval_halfTurn_neg j)
  have hDiag (i : Fin 6) : R i i = a*z := by
    have h0 : I (u i) (u i) = 0 := by
      have h := gaussianRationalIntersection_swap p hp (u i) (u i)
      linarith
    have hPair : I (u i) (D (u i)) = 2*m := gaussianReferenceInterval_diagonalPairing i
    rw [hREntry,h0,hPair,map_zero,zero_add,map_mul,map_ofNat]
    change (2 : L)⁻¹ * (z * (2 * a)) = a*z
    ring
  have hNear (i j : Fin 6) (hij : j.val = i.val+1) : R i j * R j i = -(a^2/2) := by
    let x := algebraMap ℚ L (I (u i) (u j))
    let y := algebraMap ℚ L (I (u i) (D (u j)))
    obtain ⟨hX,hY⟩ := gaussianReferenceInterval_neighbouringPairings_sq i j hij
    have hx : x^2 = a^2 := by rw [← map_pow,← map_pow,hX]
    have hy : y^2 = a^2 := by rw [← map_pow,← map_pow,hY]
    have hswap := gaussianRationalIntersection_swap p hp (u j) (u i)
    have hswapD := gaussianRationalIntersection_deck_swap p hp ζ hζ (u i) (u j) (gaussianReferenceInterval_halfTurn_neg j)
    change I (u j) (u i) = -I (u i) (u j) at hswap
    change I (u j) (D (u i)) = I (u i) (D (u j)) at hswapD
    rw [hREntry,hREntry,hswap,hswapD,map_neg]
    exact gaussianIntervalOppositeEntries_mul z a x y hSq hx hy
  let c : ℚ := (2*m)⁻¹
  let A := compactPrimitiveHermitianGram b p hp ζ hζ e
  let B := algebraMap ℚ (PrimitiveDeckField b) c • A
  have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) hm)
  have hB : Matrix.IsHermitian B := by
    have hA : Matrix.IsHermitian A := compactPrimitiveHermitianGram_star b p hp ζ hζ e
    exact hA.smul ((primitiveDeckConjugation b).commutes c)
  have hEntry (i j : Fin 6) : σ (B i j) = (z / a) * R i j := by
    have hRaw : R i j = σ (A i j) / (2 * z) := by
      let v := compactPeriodPrimitiveOfHomology b p hp ζ hζ
      have hRij : R i j = σ (compactPrimitiveHermitian b p hp ζ hζ (v (u j)) (v (u i))) /
          (2 * σ (primitiveDeckImaginary b)) :=
        compactPeriodIntervalPairingMatrix_hermitian b p hp ζ hζ L z hz u i j
      have heq : A i j = compactPrimitiveHermitian b p hp ζ hζ (v (u j)) (v (u i)) :=
        congrArg₂ (compactPrimitiveHermitian b p hp ζ hζ) (he j) (he i)
      have hν : σ (primitiveDeckImaginary b) = z := primitiveDeckFieldEmbedding_root b z hz
      rw [heq, ← hν]
      exact hRij
    have hMul := (eq_div_iff (mul_ne_zero two_ne_zero hz₀)).mp hRaw
    change σ (algebraMap ℚ (PrimitiveDeckField b) c * A i j) = _
    have hScalar : σ (algebraMap ℚ (PrimitiveDeckField b) c) = algebraMap ℚ L c :=
      (primitiveDeckFieldEmbedding b z hz).commutes c
    rw [map_mul,hScalar,hMul.symm]
    change algebraMap ℚ L ((2*m)⁻¹) * (R i j * (2*z)) = _
    rw [map_inv₀,map_mul,map_ofNat]
    change (2 * a)⁻¹ * (R i j * (2*z)) = (z/a) * R i j
    exact normalizeEntry a z (R i j) ha
  refine ⟨e,c,hc,hB,?_,?_,?_⟩
  · intro i
    change B i i = -1
    refine σ.injective ?_
    rw [hEntry,hDiag,map_neg,map_one]
    calc
      _ = z*z := by field_simp [ha]
      _ = -1 := by simpa only [pow_two] using hSq
  · intro i j hij
    change B i j * B j i = 1 / 2
    refine σ.injective ?_
    rw [map_mul, hEntry i j, hEntry j i,map_div₀,map_one,map_ofNat]
    exact normalizeNeighbouringProduct a z (R i j) (R j i) ha hSq (hNear i j hij)
  · intro i j hij
    change B i j = 0
    refine σ.injective ?_
    have hzero : R i j = 0 := gaussianReferenceIntervalPairingMatrix_far L z i j hij
    rw [hEntry i j,hzero,mul_zero,map_zero]

#print axioms exists_gaussianReferencePrimitiveNorm
#print axioms exists_gaussianReferencePrimitiveBandedGram

end

end MumfordUpstream.CyclicPeriodCompactCurve
