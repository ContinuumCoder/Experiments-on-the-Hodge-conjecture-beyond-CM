import MumfordUpstream.GaussianHalfTurnPairing
import MumfordUpstream.CyclicPeriodIntervalBasis
import MumfordUpstream.IntervalDeterminantComparison

/-! The arithmetic determinant of the Gaussian matrix assembled from
ordinary half-turn interval differences. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.TwistedPairing
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ^4 = 1)

private abbrev b := CoverType.gaussian
private abbrev H := compactPeriodRationalH1 b p hp
private abbrev I := compactPeriodCurveIntersection b p hp
private abbrev D := (singularHomologyPushforward (R := ℚ)
  (compactPeriodDeckPointMap b p hp ζ hζ) 1).hom

theorem gaussianRationalIntersection_swap (u v : H p hp) : I p hp u v = -I p hp v u := by
  let F := compactPeriodCurveDuality b p hp
  obtain ⟨a,rfl⟩ := (ConcreteCategory.bijective_of_isIso F.hom).surjective u
  obtain ⟨c,rfl⟩ := (ConcreteCategory.bijective_of_isIso F.hom).surjective v
  have h := OAI.AlgebraicTopology.Products.CupGradedCommutativity.singularCohomologyCup_graded_comm
    (schemePointSpace (compactPeriodVariety b p hp).toOver) (R := ℚ) c a
  simp only [show (1 : ℕ) * 1 = 1 from rfl,pow_one,neg_smul,one_smul,
    OAI.AlgebraicTopology.Products.CupCohomologyAlgebra.cohomologyCast,LinearMap.id_apply] at h
  have hc : compactPeriodRationalCup b p hp c a = -compactPeriodRationalCup b p hp a c := by
    unfold compactPeriodRationalCup
    simp only [LinearMap.compr₂_apply,h,map_neg]
  exact (compactPeriodCurveIntersection_dual_cup b p hp a c).trans
    (hc.trans (congrArg Neg.neg (compactPeriodCurveIntersection_dual_cup b p hp c a).symm))

theorem gaussianRationalIntersection_deck_swap (u v : H p hp)
    (hHalf : (D p hp ζ hζ ^ 2) v = -v) :
    I p hp v (D p hp ζ hζ u) = I p hp u (D p hp ζ hζ v) := by
  let D := D p hp ζ hζ
  have h := compactPeriodCurveIntersection_deck b p hp ζ hζ u (D v)
  have h₂ : D (D v) = -v := by
    rw [← End.mul_apply,← pow_two]
    exact hHalf
  change I p hp (D u) (D (D v)) = I p hp u (D v) at h
  rw [h₂] at h
  change compactPeriodCurveIntersectionForm b p hp (D u) (-v) = _ at h
  rw [map_neg] at h
  exact (gaussianRationalIntersection_swap p hp v (D u)).trans h

private theorem halfTurn_baseChange (K : Subfield ℂ) (v : H p hp)
    (hHalf : (D p hp ζ hζ ^ 2) v = -v) :
    ((compactPeriodHomologyDeck K b p hp ζ hζ)^2) ((1 : K) ⊗ₜ[ℚ] v) = -((1 : K) ⊗ₜ[ℚ] v) := by
  let φ := Module.End.baseChangeHom ℚ K (H p hp)
  change (φ (D p hp ζ hζ)^2) ((1 : K) ⊗ₜ[ℚ] v) = _
  rw [← map_pow]
  change ((D p hp ζ hζ ^ 2).baseChange K) ((1 : K) ⊗ₜ[ℚ] v) = _
  rw [LinearMap.baseChange_tmul,hHalf,TensorProduct.tmul_neg]

theorem gaussianIntervalPairingMatrix_apply (K : Subfield ℂ) (z : K) (hz : z^2 = -1)
    (u : Fin 6 → H p hp) (i j : Fin 6) (hHalf : (D p hp ζ hζ ^ 2) (u j) = -u j) :
    compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u i j =
      (2 : K)⁻¹ * (algebraMap ℚ K (I p hp (u i) (u j)) +
        z * algebraMap ℚ K (I p hp (u i) (D p hp ζ hζ (u j)))) := by
  unfold compactPeriodIntervalPairingMatrix
  rw [Matrix.of_apply]
  have h := halfTurn_baseChange p hp ζ hζ K (u j) hHalf
  exact gaussianHalfTurnIntersection p hp ζ hζ K z hz (u i) (u j) h

theorem gaussianIntervalOppositeEntries_mul {K : Type*} [Field K] [CharZero K]
    (z c x y : K) (hz : z^2 = -1) (hx : x^2 = c^2) (hy : y^2 = c^2) :
    ((2 : K)⁻¹*(x+z*y)) * ((2 : K)⁻¹*(-x+z*y)) = -(c^2/2) := by
  calc
    _ = (z^2*y^2-x^2)/4 := by ring
    _ = _ := by rw [hz,hx,hy]; ring

private theorem gaussianDet_from_entries {K : Type*} [Field K] [CharZero K]
    (z c : K) (hz : z^2 = -1) (hc : c ≠ 0) (M : Matrix (Fin 6) (Fin 6) K)
    (hdiag : ∀ i, M i i = c*z)
    (hnear : ∀ i j : Fin 6, j.val = i.val+1 → M i j * M j i = -(c^2/2))
    (hfar : ∀ i j : Fin 6, i.val+1 < j.val ∨ j.val+1 < i.val → M i j = 0) :
    M.det = c^6/8 := by
  let N := c⁻¹ • M
  have hd (i : Fin 6) : N i i = (1-z^2)/(1-z)^2 := by
    change c⁻¹ * M i i = _
    rw [hdiag,(gaussian_entries z hz).1,inv_mul_cancel_left₀ hc]
  have hn (i j : Fin 6) (hij : j.val = i.val+1) :
      N i j * N j i = (-1/(1-z))*(-z/(1-z)) := by
    have hp : (-1/(1-z))*(-z/(1-z)) = -(1/2) := by
      rw [div_mul_div_comm,← pow_two,neg_mul_neg,one_mul,(gaussian_entries z hz).2]
    change c⁻¹ * M i j * (c⁻¹ * M j i) = _
    calc
      _ = (c⁻¹)^2 * (M i j * M j i) := by ring
      _ = _ := by rw [hnear i j hij,hp]; field_simp
  have hf (i j : Fin 6) (hij : i.val+1 < j.val ∨ j.val+1 < i.val) : N i j = 0 := by
    change c⁻¹ * M i j = 0
    rw [hfar i j hij,mul_zero]
  have hDet : N.det = (1/8 : K) :=
    (det_eq_of_banded_entries N _ _ _ hd hn hf).trans
      ((gaussianMinor_eq_det z hz 6).trans (gaussian_sixth_minor z hz))
  have hN : c • N = M := smul_inv_smul₀ hc M
  rw [← hN,Matrix.det_smul,Fintype.card_fin,hDet]
  ring

/-- Only the absolute neighbouring intersections, the common diagonal
rotation intersection, and the off-band zeros affect the determinant. -/
theorem gaussianIntervalDeterminant_of_rationalPairs (K : Subfield ℂ) (z : K) (hz : z^2 = -1)
    (u : Fin 6 → H p hp) (m : ℚ) (hm : m ≠ 0)
    (hHalf : ∀ i, (D p hp ζ hζ ^ 2) (u i) = -u i)
    (hdiag : ∀ i, I p hp (u i) (D p hp ζ hζ (u i)) = 2*m)
    (hnear : ∀ i j : Fin 6, j.val = i.val+1 →
      (I p hp (u i) (u j))^2 = m^2 ∧ (I p hp (u i) (D p hp ζ hζ (u j)))^2 = m^2)
    (hfar : ∀ i j : Fin 6, i.val+1 < j.val ∨ j.val+1 < i.val →
      compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u i j = 0) :
    (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det = (algebraMap ℚ K m)^6 / 8 := by
  let M := compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u
  let c := algebraMap ℚ K m
  let im := algebraMap ℚ K
  let d := D p hp ζ hζ
  have hc : c ≠ 0 := (map_ne_zero im).mpr hm
  have hM (i j : Fin 6) : M i j =
      (2 : K)⁻¹ * (im (I p hp (u i) (u j)) + z * im (I p hp (u i) (d (u j)))) :=
    gaussianIntervalPairingMatrix_apply p hp ζ hζ K z hz u i j (hHalf j)
  have hbDiag (i : Fin 6) : M i i = c*z := by
    have hZero : I p hp (u i) (u i) = 0 := by
      have h := gaussianRationalIntersection_swap p hp (u i) (u i)
      linarith
    have hx : im (I p hp (u i) (u i)) = 0 := (congrArg im hZero).trans (map_zero im)
    have hy : im (I p hp (u i) (d (u i))) = 2*c := by
      exact (congrArg im (hdiag i)).trans ((map_mul im 2 m).trans (by rw [map_ofNat]))
    exact (hM i i).trans (by rw [hx,hy,zero_add]; ring)
  have hbNear (i j : Fin 6) (hij : j.val = i.val+1) :
      M i j * M j i = -(c^2/2) := by
    have hx := congrArg im (hnear i j hij).1
    have hy := congrArg im (hnear i j hij).2
    rw [map_pow,map_pow] at hx hy
    have hx' : im (I p hp (u j) (u i)) = -im (I p hp (u i) (u j)) :=
      (congrArg im (gaussianRationalIntersection_swap p hp (u j) (u i))).trans (map_neg im _)
    have hy' : im (I p hp (u j) (d (u i))) = im (I p hp (u i) (d (u j))) :=
      congrArg im (gaussianRationalIntersection_deck_swap p hp ζ hζ (u i) (u j) (hHalf j))
    have hrev := (hM j i).trans (congrArg₂ (fun x y : K => (2 : K)⁻¹ * (x + z*y)) hx' hy')
    exact (congrArg₂ (· * ·) (hM i j) hrev).trans (gaussianIntervalOppositeEntries_mul z c _ _ hz hx hy)
  exact gaussianDet_from_entries z c hz hc M hbDiag hbNear hfar

/-- On the Gaussian curve the actual interval determinant (m^6/8)
gives the required rational norm class. -/
theorem gaussianPrimitiveNorm_of_intervalDeterminant (K : Subfield ℂ)
    (z : K) (hz : IsPrimitiveRoot z 4) (hSq : z^2 = -1)
    (hgen : IsPrimitiveRoot ζ 4) (u : Fin 6 → H p hp) (m : ℚ) (hm : m ≠ 0)
    (hdet : (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det = (algebraMap ℚ K m)^6 / 8) :
    ∃ e : Basis (Fin 6) (PrimitiveDeckField b)
        (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range,
      NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ e) := by
  have hScale : (-2 : ℚ)*m ≠ 0 := mul_ne_zero (by norm_num) hm
  apply exists_compactPrimitiveNorm_of_intervalDeterminant b p hp ζ hζ K z hgen hz u (-2*m) hScale
  dsimp only
  let σ := primitiveDeckFieldEmbedding b z hz
  have hθ : σ (primitiveDeckImaginary b) = z := primitiveDeckFieldEmbedding_root b z hz
  change (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det =
    (2 * σ (primitiveDeckImaginary b))⁻¹ ^ 6 *
      σ ((algebraMap ℚ (PrimitiveDeckField b) (-2*m))^6 * (primitiveIntervalHermitianMatrix b).det)
  rw [hdet,hθ,gaussian_primitiveIntervalHermitian_det]
  simp only [map_mul,map_pow,map_neg,map_ofNat,map_one,map_div₀,AlgHom.commutes]
  have hz₆ : z^6 = -1 := by
    rw [show 6 = 2*3 by decide,pow_mul,hSq]
    norm_num
  rw [inv_pow,mul_pow,hz₆,mul_neg,mul_one,inv_neg]
  ring

#print axioms gaussianIntervalDeterminant_of_rationalPairs
#print axioms gaussianPrimitiveNorm_of_intervalDeterminant

end

end MumfordUpstream.CyclicPeriodCompactCurve
