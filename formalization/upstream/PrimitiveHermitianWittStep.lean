import MumfordUpstream.PrimitiveHermitianMeyerReduction
import MumfordUpstream.PrimitiveHermitianComplexComplement

/-! One rational Witt descent preserves the signed determinant norm and
the lower bounds for the complex positive and negative dimensions. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (b : CoverType) (k : ℕ)

private abbrev K := PrimitiveDeckField b
private abbrev I (k : ℕ) := Fin 2 ⊕ Fin (2*k)

private theorem primitiveHermitian_witt_residual_norm
    (a d : K b) (u w : K b) (hNorm : algebraMap ℚ (K b) (Algebra.norm ℚ w) = (-1)^(k+1)*a)
    (hDet : d = -(algebraMap ℚ (K b) (Algebra.norm ℚ u)*a)) :
    algebraMap ℚ (K b) (Algebra.norm ℚ (u*w)) = (-1)^k*d := by
  rw [map_mul,map_mul,hNorm,hDet,pow_succ]
  ring

/-- Starting with equal lower bounds for the complex positive and
negative dimensions, one invocation of rational Meyer splits a native
plane, drops those lower bounds by one, and preserves the required
signed determinant norm on the complement. -/
theorem primitiveHermitian_witt_step_of_meyer
    (hk : 0 < k) (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree)
    (A : Matrix (I k) (I k) (K b)) (hA : A.IsHermitian) (hAd : A.det ≠ 0)
    (hNorm : ∃ w : K b, w ≠ 0 ∧ algebraMap ℚ (K b) (Algebra.norm ℚ w) = (-1)^(k+1)*A.det)
    (meyer : ∀ Q : QuadraticForm ℚ (I k → K b), 5 ≤ Module.finrank ℚ (I k → K b) →
      (∃ x, 0 < Q x) → (∃ y, Q y < 0) → ∃ v, v ≠ 0 ∧ Q v = 0) :
    let σ := (primitiveDeckFieldEmbedding b z hz).toRingHom
    ∀ Wpos Wneg : Submodule ℂ (I k → ℂ),
      (k+1 ≤ Module.finrank ℂ Wpos) → (k+1 ≤ Module.finrank ℂ Wneg) →
      (∀ x ∈ Wpos, x ≠ 0 → 0 < hermitianSquareReal (σ.mapMatrix A) x) →
      (∀ x ∈ Wneg, x ≠ 0 → hermitianSquareReal (σ.mapMatrix A) x < 0) →
      ∃ (U : Matrix (I k) (I k) (K b)) (B : Matrix (Fin (2*k)) (Fin (2*k)) (K b)),
        U.det ≠ 0 ∧ B.IsHermitian ∧ B.det ≠ 0 ∧
        Uᴴ*A*U = Matrix.fromBlocks (primitiveHermitianHyperbolicBlock b) 0 0 B ∧
        (∃ w : K b, w ≠ 0 ∧ algebraMap ℚ (K b) (Algebra.norm ℚ w) = (-1)^k*B.det) ∧
        ∃ Vpos Vneg : Submodule ℂ (Fin (2*k) → ℂ),
          k ≤ Module.finrank ℂ Vpos ∧ k ≤ Module.finrank ℂ Vneg ∧
          (∀ x ∈ Vpos, x ≠ 0 → 0 < hermitianSquareReal (σ.mapMatrix B) x) ∧
          (∀ x ∈ Vneg, x ≠ 0 → hermitianSquareReal (σ.mapMatrix B) x < 0) := by
  intro σ Wpos Wneg hDimP hDimN hPos hNeg
  have hVector (W : Submodule ℂ (I k → ℂ)) (hDim : k+1 ≤ Module.finrank ℂ W) :
      ∃ x ∈ W, x ≠ 0 := by
    have hne : W ≠ ⊥ := by
      intro hbot
      rw [hbot,finrank_bot] at hDim
      omega
    exact Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨x,hx,hx₀⟩ := hVector Wpos hDimP
  obtain ⟨y,hy,hy₀⟩ := hVector Wneg hDimN
  have hSize : 3 ≤ Fintype.card (I k) := by
    simp [I]
    omega
  obtain ⟨v,hv,hvQ⟩ := primitiveHermitian_isotropic_of_meyer b z hz A hA hSize meyer
    ⟨x,hPos x hx hx₀⟩ ⟨y,hNeg y hy hy₀⟩
  obtain ⟨U,B,hUd,hBh,hBd,hAB,hDet⟩ :=
    primitiveHermitian_split_plane_from_isotropic b A hA hAd v hv hvQ
  have hUc : (σ.mapMatrix U).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).mpr hUd
  have hUstar : σ.mapMatrix Uᴴ = (σ.mapMatrix U)ᴴ := by
    ext i j
    exact primitiveDeckFieldEmbedding_star b z hz (U j i)
  have hABC : (σ.mapMatrix U)ᴴ * (σ.mapMatrix A) * (σ.mapMatrix U) =
      Matrix.fromBlocks complexHermitianHyperbolicBlock 0 0 (σ.mapMatrix B) := by
    have h := congrArg σ.mapMatrix hAB
    rw [map_mul,map_mul,hUstar] at h
    rw [h]
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j <;>
        simp [primitiveHermitianHyperbolicBlock,complexHermitianHyperbolicBlock]
    · simp
    · simp
    · rfl
  obtain ⟨Vpos,hVP,hP⟩ := signed_definite_subspace_of_complex_plane_complement
    (σ.mapMatrix B) (σ.mapMatrix A) (σ.mapMatrix U) hUc hABC 1 (Or.inl rfl) Wpos (by simpa using hPos)
  obtain ⟨Vneg,hVN,hN⟩ := signed_definite_subspace_of_complex_plane_complement
    (σ.mapMatrix B) (σ.mapMatrix A) (σ.mapMatrix U) hUc hABC (-1) (Or.inr rfl) Wneg (by simpa using hNeg)
  obtain ⟨w,hw,hwN⟩ := hNorm
  have hNormB := primitiveHermitian_witt_residual_norm b k A.det B.det U.det w hwN hDet
  have hVP' : k ≤ Module.finrank ℂ Vpos := Nat.le_of_succ_le_succ (hDimP.trans hVP)
  have hVN' : k ≤ Module.finrank ℂ Vneg := Nat.le_of_succ_le_succ (hDimN.trans hVN)
  exact ⟨U,B,hUd,hBh,hBd,hAB,⟨U.det*w,mul_ne_zero hUd hw,hNormB⟩,
    Vpos,Vneg,hVP',hVN',by simpa using hP,by simpa using hN⟩

#print axioms primitiveHermitian_witt_step_of_meyer

end

end MumfordUpstream.CyclicPeriodCompactCurve
