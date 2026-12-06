import MumfordUpstream.PrimitiveHermitianWittStep

/-! Witt descent to binary forms, with the rational isotropy theorem
of Meyer as the sole arithmetic input. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

variable (b : CoverType)

private abbrev K := PrimitiveDeckField b
private abbrev I (k : ℕ) := Fin 2 ⊕ Fin (2*k)
private abbrev D (r : ℕ) := Fin (2*(r+1))

private def planeIndex (k : ℕ) : I k ≃ D k :=
  (finSumFinEquiv : Fin 2 ⊕ Fin (2*k) ≃ Fin (2+2*k)).trans (finCongr (by omega))

@[simp] private theorem planeIndex_left_val (k : ℕ) (i : Fin 2) :
    (planeIndex k (.inl i)).val = i.val := rfl

@[simp] private theorem planeIndex_right_val (k : ℕ) (i : Fin (2*k)) :
    (planeIndex k (.inr i)).val = 2+i.val := rfl

/-- The block diagonal hyperbolic Gram with adjacent paired coordinates.
The index `r` counts the planes after the first. -/
def successiveHyperbolicGram : (r : ℕ) → Matrix (D r) (D r) (K b)
  | 0 => primitiveHermitianHyperbolicBlock b
  | r+1 => Matrix.reindex (planeIndex (r+1)) (planeIndex (r+1))
      (Matrix.fromBlocks (primitiveHermitianHyperbolicBlock b) 0 0 (successiveHyperbolicGram r))

private theorem reindex_conjTranspose {ι κ : Type} (e : ι ≃ κ) (A : Matrix ι ι (K b)) :
    (Matrix.reindex e e A)ᴴ = Matrix.reindex e e Aᴴ := rfl

private theorem reindex_complex_embedding {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι (K b))
    (σ : K b →+* ℂ) :
    σ.mapMatrix (Matrix.reindex e e A) = Matrix.reindex e e (σ.mapMatrix A) := rfl

private theorem reindex_product {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : Matrix ι ι (K b)) :
    Matrix.reindex e e (A*B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  exact (Matrix.reindexLinearEquiv_mul (K b) (K b) e e e A B).symm

private theorem reindex_back {ι κ : Type} (e : ι ≃ κ) (A : Matrix ι ι (K b)) :
    Matrix.reindex e.symm e.symm (Matrix.reindex e e A) = A := by
  ext i j
  simp [Matrix.reindex_apply]

/-- The signed determinant norm and sufficient positive and negative
dimensions force a complete hyperbolic splitting by repeated Meyer
and the final rank-two norm criterion. -/
theorem primitiveHermitian_split_of_meyer
    (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree)
    (meyer : ∀ (ι : Type) [Fintype ι] (Q : QuadraticForm ℚ (ι → K b)),
      5 ≤ Module.finrank ℚ (ι → K b) →
      (∃ x, 0 < Q x) → (∃ y, Q y < 0) → ∃ v, v ≠ 0 ∧ Q v = 0) :
    ∀ (r : ℕ) (A : Matrix (D r) (D r) (K b)), A.IsHermitian → A.det ≠ 0 →
      (∃ w : K b, w ≠ 0 ∧ algebraMap ℚ (K b) (Algebra.norm ℚ w) = (-1)^(r+1)*A.det) →
      let σ := (primitiveDeckFieldEmbedding b z hz).toRingHom
      ∀ Wpos Wneg : Submodule ℂ (D r → ℂ),
        (r+1 ≤ Module.finrank ℂ Wpos) → (r+1 ≤ Module.finrank ℂ Wneg) →
        (∀ x ∈ Wpos, x ≠ 0 → 0 < hermitianSquareReal (σ.mapMatrix A) x) →
        (∀ x ∈ Wneg, x ≠ 0 → hermitianSquareReal (σ.mapMatrix A) x < 0) →
        ∃ U : Matrix (D r) (D r) (K b), U.det ≠ 0 ∧ Uᴴ*A*U = successiveHyperbolicGram b r := by
  intro r
  induction r with
  | zero =>
    intro A hA hAd hN σ Wpos Wneg hDimP hDimN hP hN'
    obtain ⟨w,hw,hNorm⟩ := hN
    have hNorm' : algebraMap ℚ (K b) (Algebra.norm ℚ w) = -A.det := by
      simpa using hNorm
    simpa only [successiveHyperbolicGram,primitiveHermitianHyperbolicBlock] using
      primitiveHermitian_binary_hyperbolic_of_negativeDetNorm b A hA hAd w hw hNorm'
  | succ r ih =>
    intro A hA hAd hN σ Wpos Wneg hDimP hDimN hP hN'
    let e := (planeIndex (r+1)).symm
    let A' := Matrix.reindex e e A
    have hA' : A'.IsHermitian := by
      change A'ᴴ = A'
      rw [reindex_conjTranspose,hA.eq]
    have hAd' : A'.det ≠ 0 := by rwa [Matrix.det_reindex_self]
    have hN'₀ : ∃ w : K b, w ≠ 0 ∧
        algebraMap ℚ (K b) (Algebra.norm ℚ w) = (-1)^((r+1)+1)*A'.det := by
      simp only [A',Matrix.det_reindex_self]
      exact hN
    obtain ⟨Wpos',hpDim',hp'⟩ := signed_definite_subspace_reindex e (σ.mapMatrix A) 1 Wpos (by simpa using hP)
    obtain ⟨Wneg',hnDim',hn'⟩ := signed_definite_subspace_reindex e (σ.mapMatrix A) (-1) Wneg (by simpa using hN')
    have hPos' : ∀ x ∈ Wpos', x ≠ 0 → 0 < hermitianSquareReal (σ.mapMatrix A') x := by
      rw [show σ.mapMatrix A' = Matrix.reindex e e (σ.mapMatrix A) from reindex_complex_embedding b e A σ]
      simpa using hp'
    have hNeg' : ∀ x ∈ Wneg', x ≠ 0 → hermitianSquareReal (σ.mapMatrix A') x < 0 := by
      rw [show σ.mapMatrix A' = Matrix.reindex e e (σ.mapMatrix A) from reindex_complex_embedding b e A σ]
      simpa using hn'
    obtain ⟨U,B,hUd,hBh,hBd,hAB,hNormB,Vpos,Vneg,hDP,hDN,hBP,hBN⟩ :=
      primitiveHermitian_witt_step_of_meyer b (r+1) (by omega) z hz A' hA' hAd' hN'₀
        (meyer (I (r+1))) Wpos' Wneg' (hpDim'.symm ▸ hDimP) (hnDim'.symm ▸ hDimN) hPos' hNeg'
    obtain ⟨V,hVd,hV⟩ := ih B hBh hBd hNormB Vpos Vneg hDP hDN hBP hBN
    let M : Matrix (I (r+1)) (I (r+1)) (K b) := Matrix.fromBlocks 1 0 0 V
    let F := U*M
    have hFd : F.det ≠ 0 := by
      rw [Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
      exact mul_ne_zero hUd hVd
    have hF : Fᴴ*A'*F = Matrix.fromBlocks (primitiveHermitianHyperbolicBlock b) 0 0
        (successiveHyperbolicGram b r) := by
      calc
        _ = Mᴴ*(Uᴴ*A'*U)*M := by simp [F,Matrix.conjTranspose_mul,mul_assoc]
        _ = _ := by
          rw [hAB]
          unfold M
          rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
          simp only [Matrix.conjTranspose_one,Matrix.conjTranspose_zero,one_mul,mul_one,
            Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,hV]
    let G := Matrix.reindex e.symm e.symm F
    have hGd : G.det ≠ 0 := by rwa [Matrix.det_reindex_self]
    refine ⟨G,hGd,?_⟩
    have h := congrArg (Matrix.reindex e.symm e.symm) hF
    rw [reindex_product,reindex_product,← reindex_conjTranspose,reindex_back] at h
    exact h

private theorem successiveHyperbolicGram_apply (r : ℕ) (i j : D r) :
    successiveHyperbolicGram b r i j =
      if i.val/2 = j.val/2 ∧ i.val%2 ≠ j.val%2 then 1 else 0 := by
  induction r with
  | zero =>
    fin_cases i <;> fin_cases j <;> simp [successiveHyperbolicGram,primitiveHermitianHyperbolicBlock]
  | succ r ih =>
    obtain ⟨i,rfl⟩ := (planeIndex (r+1)).surjective i
    obtain ⟨j,rfl⟩ := (planeIndex (r+1)).surjective j
    simp only [successiveHyperbolicGram,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j <;> simp [primitiveHermitianHyperbolicBlock]
    · simp only [Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,planeIndex_left_val,planeIndex_right_val]
      simp only [ite_eq_right (show ¬ (i.val/2 = (2+j.val)/2 ∧ i.val%2 ≠ (2+j.val)%2) by omega)]
    · simp only [Matrix.fromBlocks_apply₂₁,Matrix.zero_apply,planeIndex_left_val,planeIndex_right_val]
      simp only [ite_eq_right (show ¬ ((2+i.val)/2 = j.val/2 ∧ (2+i.val)%2 ≠ j.val%2) by omega)]
    · rw [Matrix.fromBlocks_apply₂₂,ih,planeIndex_right_val,planeIndex_right_val]
      have he : ((2+i.val)/2 = (2+j.val)/2 ∧ (2+i.val)%2 ≠ (2+j.val)%2) ↔
          (i.val/2 = j.val/2 ∧ i.val%2 ≠ j.val%2) := by omega
      simp only [he]

/-- The permutation taking positive and negative coordinates of each
hyperbolic plane to its adjacent pair. -/
def interleavedHyperbolicCoordinates (r : ℕ) : (Fin (r+1) ⊕ Fin (r+1)) ≃ D r where
  toFun := Sum.elim (fun i => ⟨2*i.val,by omega⟩) (fun i => ⟨2*i.val+1,by omega⟩)
  invFun i := if i.val%2 = 0 then .inl ⟨i.val/2,by omega⟩ else .inr ⟨i.val/2,by omega⟩
  left_inv i := by
    rcases i with i|i
    · change (if (2*i.val)%2 = 0 then Sum.inl _ else Sum.inr _) = _
      rw [ite_eq_left (by omega)]
      congr
      simp only [Sum.elim_inl]
      omega
    · change (if (2*i.val+1)%2 = 0 then Sum.inl _ else Sum.inr _) = _
      rw [ite_eq_right (by omega)]
      congr
      simp only [Sum.elim_inr]
      omega
  right_inv i := by
    apply Fin.ext
    change (Sum.elim (fun j : Fin (r+1) => ⟨2*j.val,by omega⟩)
      (fun j : Fin (r+1) => ⟨2*j.val+1,by omega⟩) (if i.val%2 = 0 then Sum.inl _ else Sum.inr _) : D r).val = _
    split <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> omega

theorem successiveHyperbolicGram_eq_reindex (r : ℕ) :
    successiveHyperbolicGram b r =
      Matrix.reindex (interleavedHyperbolicCoordinates r) (interleavedHyperbolicCoordinates r)
        (Matrix.fromBlocks 0 1 1 0 : Matrix (Fin (r+1) ⊕ Fin (r+1)) (Fin (r+1) ⊕ Fin (r+1)) (K b)) := by
  ext i j
  obtain ⟨i,rfl⟩ := (interleavedHyperbolicCoordinates r).surjective i
  obtain ⟨j,rfl⟩ := (interleavedHyperbolicCoordinates r).surjective j
  rw [successiveHyperbolicGram_apply]
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases i with i|i <;> rcases j with j|j
  · simp [interleavedHyperbolicCoordinates]
  · change (if 2*i.val/2 = (2*j.val+1)/2 ∧ (2*i.val)%2 ≠ (2*j.val+1)%2 then _ else _) =
      (1 : Matrix (Fin (r+1)) (Fin (r+1)) (K b)) i j
    simp only [Matrix.one_apply,Fin.ext_iff]
    have h : (2*i.val/2 = (2*j.val+1)/2 ∧ (2*i.val)%2 ≠ (2*j.val+1)%2) ↔ i.val = j.val := by omega
    simp only [h]
  · change (if (2*i.val+1)/2 = 2*j.val/2 ∧ (2*i.val+1)%2 ≠ (2*j.val)%2 then _ else _) =
      (1 : Matrix (Fin (r+1)) (Fin (r+1)) (K b)) i j
    simp only [Matrix.one_apply,Fin.ext_iff]
    have h : ((2*i.val+1)/2 = 2*j.val/2 ∧ (2*i.val+1)%2 ≠ (2*j.val)%2) ↔ i.val = j.val := by omega
    simp only [h]
  · simp [interleavedHyperbolicCoordinates]

/-- Rational Meyer supplies the arithmetic split needed for the
native difference of the two rank-six period forms. -/
theorem primitiveHermitian_difference_rationalSplit_of_meyer
    (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree)
    (meyer : ∀ (ι : Type) [Fintype ι] (Q : QuadraticForm ℚ (ι → K b)),
      5 ≤ Module.finrank ℚ (ι → K b) →
      (∃ x, 0 < Q x) → (∃ y, Q y < 0) → ∃ v, v ≠ 0 ∧ Q v = 0)
    (A : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) (K b)) (hA : A.IsHermitian)
    (hNorm : ∃ u : K b, u ≠ 0 ∧ algebraMap ℚ (K b) (Algebra.norm ℚ u) = A.det)
    (hSplit : ∃ T : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℂ, T.det ≠ 0 ∧
      Tᴴ * (primitiveDeckFieldEmbedding b z hz).toRingHom.mapMatrix A * T = Matrix.fromBlocks 0 1 1 0) :
    ∃ U : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) (K b), U.det ≠ 0 ∧
      Uᴴ*A*U = Matrix.fromBlocks 0 1 1 0 := by
  let σ := (primitiveDeckFieldEmbedding b z hz).toRingHom
  obtain ⟨T,hTd,hT⟩ := hSplit
  obtain ⟨p,hPd,hP⟩ := signed_definite_subspace_of_complex_split (σ.mapMatrix A) T hTd hT 1 (Or.inl rfl)
  obtain ⟨n,hNd,hN⟩ := signed_definite_subspace_of_complex_split (σ.mapMatrix A) T hTd hT (-1) (Or.inr rfl)
  let e := interleavedHyperbolicCoordinates 5
  let A' := Matrix.reindex e e A
  have hA' : A'.IsHermitian := (Matrix.isHermitian_reindex_iff e).mpr hA
  obtain ⟨w,hw,hwN⟩ := hNorm
  have hAd : A.det ≠ 0 := by
    rw [← hwN]
    exact (map_ne_zero (algebraMap ℚ (K b))).mpr ((Algebra.norm_ne_zero_iff (R := ℚ)).mpr hw)
  have hAd' : A'.det ≠ 0 := by rwa [Matrix.det_reindex_self]
  have hNorm' : ∃ u : K b, u ≠ 0 ∧ algebraMap ℚ (K b) (Algebra.norm ℚ u) = (-1)^(5+1)*A'.det :=
    ⟨w,hw,by rwa [show (-1 : K b)^(5+1) = 1 by norm_num,one_mul,Matrix.det_reindex_self]⟩
  obtain ⟨p',hp',hp⟩ := signed_definite_subspace_reindex e (σ.mapMatrix A) 1 p hP
  obtain ⟨n',hn',hn⟩ := signed_definite_subspace_reindex e (σ.mapMatrix A) (-1) n hN
  have hPos : ∀ x ∈ p', x ≠ 0 → 0 < hermitianSquareReal (σ.mapMatrix A') x := by
    rw [show σ.mapMatrix A' = Matrix.reindex e e (σ.mapMatrix A) from reindex_complex_embedding b e A σ]
    simpa using hp
  have hNeg : ∀ x ∈ n', x ≠ 0 → hermitianSquareReal (σ.mapMatrix A') x < 0 := by
    rw [show σ.mapMatrix A' = Matrix.reindex e e (σ.mapMatrix A) from reindex_complex_embedding b e A σ]
    simpa using hn
  have hdp : 6 ≤ Module.finrank ℂ p' := by rw [hp',hPd,Fintype.card_fin]
  have hdn : 6 ≤ Module.finrank ℂ n' := by rw [hn',hNd,Fintype.card_fin]
  obtain ⟨F,hFd,hF⟩ := primitiveHermitian_split_of_meyer b z hz meyer 5 A' hA' hAd' hNorm'
    p' n' hdp hdn hPos hNeg
  let U := Matrix.reindex e.symm e.symm F
  refine ⟨U,by rwa [Matrix.det_reindex_self],?_⟩
  have h := congrArg (Matrix.reindex e.symm e.symm) hF
  rw [reindex_product,reindex_product,← reindex_conjTranspose,reindex_back,
    successiveHyperbolicGram_eq_reindex,reindex_back] at h
  exact h

#print axioms primitiveHermitian_split_of_meyer
#print axioms primitiveHermitian_difference_rationalSplit_of_meyer

end

end MumfordUpstream.CyclicPeriodCompactCurve
