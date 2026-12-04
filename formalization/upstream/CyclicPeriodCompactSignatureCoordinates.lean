import Mumford.BallPeriods
import MumfordUpstream.CyclicPeriodCompactGramAction
import MumfordUpstream.PrimitiveHermitianComplexComplement

/-! Signature coordinates for the actual compact Betti ball and its
rational Hermitian matrix. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.BallPeriods Mumford.HermitianReflection
open scoped Matrix TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

private abbrev I := Mumford.BallPeriods.Index (Fin 5)

def primitivePeriodBallIndex : Fin 6 ≃ I := Fintype.equivOfCardEq (by simp [I,Mumford.BallPeriods.Index])

private theorem signatureMatrix_squareRe (v : I → ℂ) :
    hermitianSquareReal signatureMatrix v = (form signature v v).re := by
  unfold hermitianSquareReal form signatureMatrix
  simp only [dotProduct,Matrix.mulVec_diagonal,Pi.star_apply,mul_assoc]

private theorem signatureMatrix_det_ne_zero : (signatureMatrix : Matrix I I ℂ).det ≠ 0 := by
  rw [signatureMatrix,Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  cases i <;> simp [signature]

private theorem signatureMatrix_definite_subspaces :
    ∃ Wpos Wneg : Submodule ℂ (I → ℂ),
      Module.finrank ℂ Wpos = 1 ∧ Module.finrank ℂ Wneg = 5 ∧
      (∀ x ∈ Wpos, x ≠ 0 → 0 < hermitianSquareReal signatureMatrix x) ∧
      (∀ x ∈ Wneg, x ≠ 0 → hermitianSquareReal signatureMatrix x < 0) := by
  have hP : Finset.univ.filter (fun i : I => 0 < 1 * signature i) = {Sum.inl ()} := by
    ext i
    cases i <;> simp [signature]
  have hN : Finset.univ.filter (fun i : I => 0 < (-1) * signature i) = Finset.univ.erase (Sum.inl ()) := by
    ext i
    cases i <;> simp [signature]
  have hd : (1 : Matrix I I ℂ).det ≠ 0 := by simp
  have hG : signatureMatrix = (1 : Matrix I I ℂ)ᴴ * Matrix.diagonal (fun i => (signature i : ℂ)) * 1 :=
    by simp [signatureMatrix]
  obtain ⟨Wpos,hp,hPW⟩ := Mumford.complexHermitian_definite_subspace_of_real_diagonal
    signatureMatrix 1 hd signature 1 hG
  obtain ⟨Wneg,hn,hNW⟩ := Mumford.complexHermitian_definite_subspace_of_real_diagonal
    signatureMatrix 1 hd signature (-1) hG
  rw [hP,Finset.card_singleton] at hp
  rw [hN,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at hn
  exact ⟨Wpos,Wneg,hp,by simpa [I,Mumford.BallPeriods.Index] using hn,
    by simpa [hermitianSquareReal] using hPW,by simpa [hermitianSquareReal] using hNW⟩

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev K := PrimitiveDeckField b
private abbrev V := (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range
private abbrev E := compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹

/-- The native compact Hermitian Gram supplies all signature coordinates
for the ball and represents the actual cup metric up to a positive real
factor. -/
theorem exists_compactPeriod_signature_coordinates_with_action
    (hRoot : IsPrimitiveRoot ζ b.coverDegree) (f : Basis (Fin 6) (K b) (V b p hp ζ hζ)) :
    let σ := primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv
    ∃ (H Hi : Matrix I I (K b)) (B Bi : Matrix I I ℂ)
      (φ : (I → ℂ) ≃ₗ[ℂ] E b p hp ζ hζ) (r : ℝ) (l : (I → ℂ) → ℂ ⊗[ℚ] V b p hp ζ hζ),
      star H = H ∧ star Hi = Hi ∧ H*Hi = 1 ∧ Hi*H = 1 ∧
      B*Bi = 1 ∧ Bi*B = 1 ∧ star B * σ.toRingHom.mapMatrix H * B = signatureMatrix ∧
      (∃ ε : ℚ, ε ≠ 0 ∧ H = Matrix.reindex primitivePeriodBallIndex primitivePeriodBallIndex
        (algebraMap ℚ (K b) ε • compactPrimitiveHermitianGram b p hp ζ hζ f)) ∧
      0 < r ∧ (∀ v : I → ℂ, (compactPeriodCupForm b p hp (φ v).val (φ v).val).re =
        r * (form signature v v).re) ∧
      (∀ x, compactPrimitiveBettiInclusion b p hp ζ hζ (l x) = (φ x).val) ∧
      ∀ (T : V b p hp ζ hζ →ₗ[K b] V b p hp ζ hζ) (x : I → ℂ),
        let q := primitivePeriodBallIndex
        let M := Matrix.reindex q q (LinearMap.toMatrix f f T)
        compactPrimitiveBettiInclusion b p hp ζ hζ ((T.restrictScalars ℚ).baseChange ℂ (l x)) =
          (φ ((Bi * σ.toRingHom.mapMatrix M * B) *ᵥ x)).val := by
  intro σ
  obtain ⟨ε,hε,c,hc,e,hForm,hBasis⟩ := exists_compactPrimitiveGram_betti_coordinates_with_basis b p hp ζ hζ hRoot f
  let q := primitivePeriodBallIndex
  let G := compactPrimitiveHermitianGram b p hp ζ hζ f
  let H := Matrix.reindex q q (algebraMap ℚ (K b) ε • G)
  let Gc := σ.toRingHom.mapMatrix G
  let Hc := σ.toRingHom.mapMatrix H
  have hε₀ : ε ≠ 0 := by rcases hε with he|he <;> simp [he]
  have hHr : Hc = Matrix.reindex q q ((ε : ℂ) • Gc) := by
    ext i j
    change σ (algebraMap ℚ (K b) ε * G (q.symm i) (q.symm j)) = (ε : ℂ) * σ (G (q.symm i) (q.symm j))
    rw [map_mul,σ.commutes]
    rfl
  have hH : H.IsHermitian := by
    have hG : G.IsHermitian := compactPrimitiveHermitianGram_star b p hp ζ hζ f
    have hεS : IsSelfAdjoint (algebraMap ℚ (K b) ε) := (primitiveDeckConjugation b).commutes ε
    exact (Matrix.isHermitian_reindex_iff q).mpr (hG.smul hεS)
  have hHc : Hc.IsHermitian := hH.map σ.toRingHom (primitiveDeckFieldEmbedding_star b ζ⁻¹ hRoot.inv)
  have hHd : H.det ≠ 0 := by
    rw [Matrix.det_reindex_self,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero (algebraMap ℚ (K b))).mpr hε₀))
      (compactPrimitiveHermitianGram_det_ne_zero b p hp ζ hζ f)
  have hHcd : Hc.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero σ).mpr hHd
  have hEval (x : Fin 6 → ℂ) :
      hermitianSquareReal ((ε : ℂ) • Gc) x =
        c * (compactPeriodCupForm b p hp (e x).val (e x).val).re := by
    unfold hermitianSquareReal
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    have he : (ε : ℂ) * (star x ⬝ᵥ (Gc *ᵥ x)) = (c : ℂ) * compactPeriodCupForm b p hp (e x).val (e x).val :=
      hForm x x
    rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hDimE : Module.finrank ℂ (E b p hp ζ hζ) = 6 := by rw [← e.finrank_eq]; simp
  let P := (compactPeriodVariety b p hp).pureBettiSubspace 1 0 ⊓ E b p hp ζ hζ
  let N := (compactPeriodVariety b p hp).pureBettiSubspace 0 1 ⊓ E b p hp ζ hζ
  have hTypes : Module.finrank ℂ P = 1 ∧ Module.finrank ℂ N = 5 := by
    let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
    exact compactPeriodBetti_inverse_hodge_finranks b p hp ζ hζ hRoot hDimE
  let F : (I → ℂ) ≃ₗ[ℂ] E b p hp ζ hζ := (LinearEquiv.funCongrLeft ℂ ℂ q).trans e
  let L := (E b p hp ζ hζ).subtype.comp F.toLinearMap
  have hEval' (x : I → ℂ) : hermitianSquareReal Hc x =
      c * (compactPeriodCupForm b p hp (L x) (L x)).re := by
    rw [hHr]
    conv_lhs => rw [show x = (x ∘ q) ∘ q.symm by funext i; simp]
    rw [hermitianSquareReal_reindex,hEval]
    rfl
  have hL : Function.Injective L := Subtype.val_injective.comp F.injective
  have hLrange : L.range = E b p hp ζ hζ := by
    unfold L
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr F.surjective,Submodule.map_top,
      Submodule.range_subtype]
  have hDim (Q : Submodule ℂ (compactPeriodBettiH1 b p hp)) (hQ : Q ≤ E b p hp ζ hζ) :
      Module.finrank ℂ (Q.comap L) = Module.finrank ℂ Q := by
    have h := (Submodule.equivMapOfInjective L hL (Q.comap L)).finrank_eq
    have he : (Q.comap L).map L = Q := Submodule.map_comap_eq_of_le (by rwa [hLrange])
    exact h.trans (congrArg (fun S : Submodule ℂ (compactPeriodBettiH1 b p hp) => Module.finrank ℂ S) he)
  let Wpos := P.comap L
  let Wneg := N.comap L
  have hWpos : ∀ x ∈ Wpos, x ≠ 0 → 0 < hermitianSquareReal Hc x := by
    intro x hx hn
    rw [hEval']
    exact mul_pos hc (compactPeriodCupForm_positive b p hp _ (show L x ∈ P from hx).1
      (fun hz => hn (hL (hz.trans (map_zero L).symm))))
  have hWneg : ∀ x ∈ Wneg, x ≠ 0 → hermitianSquareReal Hc x < 0 := by
    intro x hx hn
    rw [hEval']
    exact mul_neg_of_pos_of_neg hc (compactPeriodCupForm_negative b p hp _ (show L x ∈ N from hx).1
      (fun hz => hn (hL (hz.trans (map_zero L).symm))))
  have hWdim : Module.finrank ℂ Wpos = 1 ∧ Module.finrank ℂ Wneg = 5 :=
    ⟨(hDim P inf_le_right).trans hTypes.1,(hDim N inf_le_right).trans hTypes.2⟩
  obtain ⟨Spos,Sneg,hDSpos,hDSneg,hSpos,hSneg⟩ := signatureMatrix_definite_subspaces
  have hSigH : (signatureMatrix : Matrix I I ℂ).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal (signature i))
  have hCard : Fintype.card I = 6 := by simp [I,Mumford.BallPeriods.Index]
  obtain ⟨B,hBd,hB⟩ := Mumford.complexHermitian_congruent_of_matching_definite_subspaces
    signatureMatrix Hc hSigH hHc signatureMatrix_det_ne_zero hHcd Spos Sneg Wpos Wneg
    hSpos hSneg hWpos hWneg (by rw [hDSpos,hDSneg,hCard]) (by rw [hWdim.1,hWdim.2,hCard])
    (hDSpos.trans hWdim.1.symm)
  let Bₗ := LinearEquiv.ofBijective B.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hBd)),
      Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hBd))⟩
  let φ := Bₗ.trans F
  let l (x : I → ℂ) : ℂ ⊗[ℚ] V b p hp ζ hζ :=
    ∑ i, (B *ᵥ x) (q i) • compactPrimitiveQuadraticSplit b p hp ζ hζ σ true (f i)
  refine ⟨H,H⁻¹,B,B⁻¹,φ,c⁻¹,l,hH,hH.inv,Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hHd),
    Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hHd),Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBd),
    Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hBd),hB,⟨ε,hε₀,rfl⟩,inv_pos.mpr hc,?_,?_,?_⟩
  · intro v
    have he := hEval' (B *ᵥ v)
    rw [← hermitianSquareReal_congruence,hB,signatureMatrix_squareRe] at he
    change (compactPeriodCupForm b p hp (L (B *ᵥ v)) (L (B *ᵥ v))).re = _
    rw [he,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
  · intro x
    change compactPrimitiveBettiInclusion b p hp ζ hζ (l x) = (e ((B *ᵥ x) ∘ q)).val
    rw [hBasis]
    simp only [l,map_sum,map_smul,Function.comp_apply]
    rfl
  · intro T x q' M
    let Tc := σ.toRingHom.mapMatrix (LinearMap.toMatrix f f T)
    let Mc := σ.toRingHom.mapMatrix M
    have hMc : Mc = Matrix.reindex q q Tc := rfl
    have hV : B *ᵥ ((B⁻¹ * Mc * B) *ᵥ x) = Mc *ᵥ (B *ᵥ x) := by
      simp only [Matrix.mulVec_mulVec]
      rw [← mul_assoc,← mul_assoc,Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBd),one_mul,
        ← Matrix.mulVec_mulVec]
    have heV : (Mc *ᵥ (B *ᵥ x)) ∘ q = Tc *ᵥ ((B *ᵥ x) ∘ q) := by
      rw [hMc]
      funext i
      simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Matrix.reindex_apply,Matrix.submatrix_apply,
        Equiv.symm_apply_apply]
      rw [← q.sum_comp]
      simp only [Equiv.symm_apply_apply]
    change compactPrimitiveBettiInclusion b p hp ζ hζ ((T.restrictScalars ℚ).baseChange ℂ (l x)) =
      (e ((B *ᵥ ((B⁻¹ * Mc * B) *ᵥ x)) ∘ q)).val
    rw [hV,heV]
    exact (compactPrimitiveBetti_coordinates_endomorphism b p hp ζ hζ hRoot f e hBasis T ((B *ᵥ x) ∘ q)).symm

/-- Signature coordinates for the native reference period. -/
theorem exists_compactPeriod_signature_coordinates
    (hRoot : IsPrimitiveRoot ζ b.coverDegree) (f : Basis (Fin 6) (K b) (V b p hp ζ hζ)) :
    let σ := primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv
    ∃ (H Hi : Matrix I I (K b)) (B Bi : Matrix I I ℂ)
      (φ : (I → ℂ) ≃ₗ[ℂ] E b p hp ζ hζ) (r : ℝ),
      star H = H ∧ star Hi = Hi ∧ H*Hi = 1 ∧ Hi*H = 1 ∧
      B*Bi = 1 ∧ Bi*B = 1 ∧ star B * σ.toRingHom.mapMatrix H * B = signatureMatrix ∧
      0 < r ∧ ∀ v : I → ℂ, (compactPeriodCupForm b p hp (φ v).val (φ v).val).re =
        r * (form signature v v).re := by
  obtain ⟨H,Hi,B,Bi,φ,r,l,hH,hHi,hHL,hHR,hBL,hBR,hB,_,hr,hMetric,_,_⟩ :=
    exists_compactPeriod_signature_coordinates_with_action b p hp ζ hζ hRoot f
  exact ⟨H,Hi,B,Bi,φ,r,hH,hHi,hHL,hHR,hBL,hBR,hB,hr,hMetric⟩

#print axioms exists_compactPeriod_signature_coordinates
#print axioms exists_compactPeriod_signature_coordinates_with_action

end

end MumfordUpstream.CyclicPeriodCompactCurve
