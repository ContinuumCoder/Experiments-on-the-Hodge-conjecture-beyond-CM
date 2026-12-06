import MumfordUpstream.EisensteinAdjacentOppositeNorm
import MumfordUpstream.EisensteinIntervalDeterminant

/-! The determinant of the compact Eisenstein pairing is computed on
six actual consecutive intervals, then transported to all configurations. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Mumford.Cubic Mumford.CyclicPeriodField Mumford.TwistedPairing
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option maxHeartbeats 700000
set_option maxRecDepth 2048

private abbrev b := CoverType.eisenstein
private abbrev p := eisensteinReferenceBranch
private abbrev hp := eisensteinReferenceBranch_injective
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
private abbrev u := eisensteinReferenceRationalInterval
private abbrev D := eisensteinReferenceDeck
private abbrev ζ := positivePrimitiveDeckRoot b
private theorem hζ : ζ^b.coverDegree = 1 := (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one
private abbrev s : ℚ := (polarBoxOrientationScale : ℚ)

private theorem hs : s ≠ 0 := Int.cast_ne_zero.mpr polarBoxOrientationScale_ne_zero

private theorem eisenstein_primitive_root_polynomial (K : Subfield ℂ) (z : K) (hz : IsPrimitiveRoot z 6) :
    z^2-z+1 = 0 := by
  have h3 : z^3 = -1 := by
    have h : (z^3)^2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
    exact (sq_eq_one_iff.mp h).resolve_left (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have hPlus : z+1 ≠ 0 := by
    intro h
    have he : z = -1 := eq_neg_of_add_eq_zero_left h
    exact hz.pow_ne_one_of_pos_of_lt (by decide) (by decide : (2:ℕ)<6) (by rw [he]; norm_num)
  have h := calc
    (z+1)*(z^2-z+1) = z^3+1 := by ring
    _ = 0 := by rw [h3,neg_add_cancel]
  exact (mul_eq_zero.mp h).resolve_left hPlus

private theorem reference_entry (K : Subfield ℂ) (z : K) (i j : Fin 6) :
    compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u i j =
      compactEisensteinOppositePairing p hp K z (u i) (u j) := by
  unfold compactPeriodIntervalPairingMatrix compactEisensteinOppositePairing
  rw [Matrix.of_apply]

attribute [local irreducible] compactEisensteinOppositePairing
attribute [local irreducible] compactPeriodIntervalPairingMatrix

private theorem reference_near (K : Subfield ℂ) (z : K) (hz : z^2-z+1=0)
    (i j : Fin 6) (hij : j.val = i.val+1) :
    let M := compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u
    M i j*M j i = (-(algebraMap ℚ K s)/2)^2 * eisensteinIntervalAdjacentProduct i.val := by
  intro M
  let v := eisensteinReferenceRight i
  let jp := eisensteinReferenceRight j
  let ip := eisensteinReferenceLeft i
  let a := eisensteinReferencePath j
  let l := affineTimePath 1 0 ≫ eisensteinReferencePath i
  have hv : p v = (i.val : ℂ)+1 := eisensteinReferenceBranch_right i
  have ha (t : TopCat.I) : π (a t) = finiteParameterPoint (p v+(t.down.val : ℂ)*(1 : ℝ)) :=
    (eisensteinReferencePath_projection j t).trans (congrArg finiteParameterPoint (by
      rw [hv,hij,Nat.cast_add,Nat.cast_one,Complex.ofReal_one,mul_one]))
  have hl (t : TopCat.I) : π (l t) = finiteParameterPoint (p v+(t.down.val : ℂ)*(-1 : ℝ)) :=
    (eisensteinReferencePath_projection i (affineTimePath 1 0 t)).trans (congrArg finiteParameterPoint (by
      rw [periodReverseTime_value,hv,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one]
      ring))
  have hJ : p v+(1:ℝ) = p jp := by simp [v,jp,hij]
  have hK : p v+(-1:ℝ) = p ip := by simp [v,ip]
  have hL₀ : D 2 (l 0) = l 0 := by
    change D 2 (eisensteinReferencePath i (affineTimePath 1 0 0)) =
      eisensteinReferencePath i (affineTimePath 1 0 0)
    rw [(affineTimePath_endpoint 1 0).1]
    exact eisensteinReferenceDeckTwo_right i
  have hL₁ : D 2 (l 1) = l 1 := by
    change D 2 (eisensteinReferencePath i (affineTimePath 1 0 1)) =
      eisensteinReferencePath i (affineTimePath 1 0 1)
    rw [(affineTimePath_endpoint 1 0).2]
    exact eisensteinReferenceDeckTwo_left i
  have hL : ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) l (D 2) hL₀ hL₁) = -u i :=
    periodPathsDifference_affineReverse (eisensteinReferencePath i) (eisensteinReferencePath i ≫ D 2)
      (eisensteinReferenceDeckTwo_left i) (eisensteinReferenceDeckTwo_right i) hL₀ hL₁
  have h := compactEisenstein_adjacentOppositePairing_mul_classes p hp v jp ip 1 (-1) (by norm_num) (by norm_num)
    hJ hK a l ha hl K z hz (eisensteinReferenceDeckTwo_left j) (eisensteinReferenceDeckTwo_right j) hL₀ hL₁
    (u j) (-u i) rfl hL
  have hSimple : eisensteinBranchSimple v = decide (i.val+1 < 4) := by
    simp [v,eisensteinReferenceBranch_simple,eisensteinReferenceRight]
  have h3 : z^3 = -1 := by linear_combination (z+1)*hz
  have h6 : z^6 = 1 := by rw [show (6:ℕ) = 3*2 by decide,pow_mul,h3]; norm_num
  have hProduct := congrArg₂ (fun a b : K => a*b) (reference_entry K z i j) (reference_entry K z j i)
  have hReverse := compactEisensteinOppositePairing_reversed_product p hp K z h6 (u i) (u j)
  have hNumeric : -(if eisensteinBranchSimple v then (algebraMap ℚ K s)^2/4 else (algebraMap ℚ K s)^2/12) =
      (-(algebraMap ℚ K s)/2)^2 * eisensteinIntervalAdjacentProduct i.val := by
    rw [hSimple]
    by_cases hv : i.val+1 < 4 <;> simp [eisensteinIntervalAdjacentProduct,hv] <;> ring
  have hLeft := Eq.trans hProduct hReverse
  have hSigned := congrArg (fun q : K => -q) h
  have hRight := Eq.trans hSigned hNumeric
  unfold M
  exact Eq.trans hLeft hRight

theorem eisensteinReference_rawDet (K : Subfield ℂ) (z : K) (hz : IsPrimitiveRoot z 6) :
    (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det = (algebraMap ℚ K (s/2))^6/3 := by
  have hZ := eisenstein_primitive_root_polynomial K z hz
  let c : K := -(algebraMap ℚ K s)/2
  let N : Matrix (Fin 6) (Fin 6) K := compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u
  have hS : c ≠ 0 := by
    have hNZ : algebraMap ℚ K s ≠ 0 := by simpa only [map_zero] using (algebraMap ℚ K).injective.ne hs
    exact div_ne_zero (neg_ne_zero.mpr hNZ) (by norm_num)
  have hFar (i j : Fin 6) (hij : i.val+1 < j.val ∨ j.val+1 < i.val) : N i j = 0 := by
    unfold N compactPeriodIntervalPairingMatrix
    rw [Matrix.of_apply]
    exact eisensteinReferenceInterval_intersection_far K z⁻¹ z i j hij
  have hd (i : Fin 6) : N i i = c*eisensteinIntervalDiagonal z i.val :=
    eisensteinReference_diagonal K z hZ i
  have hn (i j : Fin 6) (hij : j.val = i.val+1) :
      N i j*N j i = c^2*eisensteinIntervalAdjacentProduct i.val := reference_near K z hZ i j hij
  have hDet := eisensteinDet_from_entries z c hZ hS N hd hn hFar
  have hScale : c^6/3 = (algebraMap ℚ K (s/2))^6/3 := by
    dsimp only [c]
    rw [map_div₀,map_ofNat]
    ring
  unfold N at hDet
  exact Eq.trans hDet hScale

/-- At every ordered branch configuration, the negative determinant
of the actual primitive Hermitian cup pairing is a quadratic norm. -/
theorem exists_compactEisensteinPrimitiveNorm
    (q : IncidenceIndex → ℂ) (hq : Function.Injective q) :
    ∃ e : Basis (Fin 6) (PrimitiveDeckField b)
        (compactPeriodRationalPrimitiveProjector b q hq ζ hζ).range,
      NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b q hq ζ hζ e) := by
  let K : Subfield ℂ := ⊤
  let z : K := ⟨ζ,Subfield.mem_top _⟩
  have hz : IsPrimitiveRoot z 6 :=
    (IsPrimitiveRoot.map_iff_of_injective (Subfield.subtype K).injective).mp
      (positivePrimitiveDeckRoot_isPrimitive b)
  exact eisensteinCompactPrimitiveNorm_of_referenceDeterminant p hp K z hz u (s/2)
    (div_ne_zero hs (by norm_num)) (eisensteinReference_rawDet K z hz) q hq

#print axioms eisensteinReference_rawDet
#print axioms exists_compactEisensteinPrimitiveNorm

end

end MumfordUpstream.CyclicPeriodCompactCurve
