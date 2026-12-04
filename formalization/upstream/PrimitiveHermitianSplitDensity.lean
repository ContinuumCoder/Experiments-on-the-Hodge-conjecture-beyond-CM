import MumfordUpstream.PrimitiveHermitianGraph
import Mumford.UnitaryDensity
import Mathlib.Topology.Algebra.Group.Matrix

/-! Rational unitary density lets a hyperbolic decomposition of the
difference form produce a graph transverse to the two summands. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Mumford.Cubic Mumford.CyclicPeriodField
open scoped Matrix Topology

noncomputable section

set_option maxHeartbeats 1800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem complex_graph_frame
    (A B P : Matrix ι ι ℂ) (hA : A.IsHermitian) (hD : A.det ≠ 0)
    (hP : Pᴴ*B*P = A) :
    ∃ G : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      Gᴴ*Matrix.fromBlocks A 0 0 (-B)*G = Matrix.fromBlocks 0 1 1 0 ∧ G.toBlocks₁₁ = 1 := by
  have hDA : IsUnit A.det := isUnit_iff_ne_zero.mpr hD
  let L := (1/2:ℂ) • A⁻¹
  have hL : Lᴴ = L := by
    simp [L,Matrix.conjTranspose_smul,Matrix.conjTranspose_nonsing_inv,hA.eq]
  have hAL : A*L = (1/2:ℂ) • 1 := by
    simp [L,Matrix.mul_smul,Matrix.mul_nonsing_inv A hDA]
  have hLA : Lᴴ*A = (1/2:ℂ) • 1 := by
    rw [hL]
    simp [L,Matrix.smul_mul,Matrix.nonsing_inv_mul A hDA]
  have hAL2 : A*L+A*L = 1 := by rw [hAL,← add_smul]; norm_num
  have hLA2 : Lᴴ*A+Lᴴ*A = 1 := by rw [hLA,← add_smul]; norm_num
  have hP' : Pᴴ*(B*P) = A := by rwa [← Matrix.mul_assoc]
  have hPL : Pᴴ*(B*(P*L)) = A*L := by
    rw [← Matrix.mul_assoc B P L,← Matrix.mul_assoc Pᴴ (B*P) L,hP']
  let G := Matrix.fromBlocks 1 L P (-(P*L))
  have hHG : Matrix.fromBlocks A 0 0 (-B)*G = Matrix.fromBlocks A (A*L) (-(B*P)) (B*(P*L)) := by
    unfold G
    rw [Matrix.fromBlocks_multiply]
    simp
  refine ⟨G,?_,rfl⟩
  rw [Matrix.mul_assoc,hHG]
  unfold G
  rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
  simp [Matrix.conjTranspose_mul,Matrix.mul_assoc,hP',hPL,hAL2,hLA2]

variable (b : CoverType)
private abbrev K := PrimitiveDeckField b

private theorem graph_first_columns
    (A B : Matrix ι ι (K b)) (W : Matrix (ι ⊕ ι) (ι ⊕ ι) (K b))
    (hW : Wᴴ * Matrix.fromBlocks A 0 0 (-B) * W = Matrix.fromBlocks 0 1 1 0) :
    (Matrix.fromRows W.toBlocks₁₁ W.toBlocks₂₁)ᴴ * Matrix.fromBlocks A 0 0 (-B) *
      Matrix.fromRows W.toBlocks₁₁ W.toBlocks₂₁ = 0 := by
  let E : Matrix (ι ⊕ ι) ι (K b) := Matrix.fromRows 1 0
  have hE : W*E = Matrix.fromRows W.toBlocks₁₁ W.toBlocks₂₁ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks W]
    unfold E
    rw [Matrix.fromBlocks_mul_fromRows]
    simp
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) (K b) := Matrix.fromBlocks 0 1 1 0
  have hJ : Eᴴ*J*E = (0 : Matrix ι ι (K b)) := by
    unfold E J
    rw [Matrix.mul_assoc,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromBlocks_mul_fromRows,Matrix.fromCols_mul_fromRows]
    simp
  rw [← hE,Matrix.conjTranspose_mul]
  calc
    _ = Eᴴ*(Wᴴ * Matrix.fromBlocks A 0 0 (-B) * W)*E := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hW]; exact hJ

/-- A hyperbolic difference and a complex comparison suffice to obtain
an isometry over the actual rational deck field. -/
theorem primitiveHermitian_isometry_of_split_difference
    (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree)
    (A B : Matrix ι ι (K b)) (hA : A.IsHermitian) (hB : B.IsHermitian) (hAd : A.det ≠ 0) (hBd : B.det ≠ 0)
    (F : Matrix (ι ⊕ ι) (ι ⊕ ι) (K b)) (hFd : F.det ≠ 0)
    (hF : Fᴴ*Matrix.fromBlocks A 0 0 (-B)*F = Matrix.fromBlocks 0 1 1 0)
    (P : Matrix ι ι ℂ)
    (hP : Pᴴ*(primitiveDeckFieldEmbedding b z hz).toRingHom.mapMatrix B*P =
      (primitiveDeckFieldEmbedding b z hz).toRingHom.mapMatrix A) :
    ∃ U : Matrix ι ι (K b), U.det ≠ 0 ∧ Uᴴ*B*U = A := by
  let e := (primitiveDeckFieldEmbedding b z hz).toRingHom
  let H : Matrix (ι ⊕ ι) (ι ⊕ ι) (K b) := Matrix.fromBlocks A 0 0 (-B)
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) (K b) := Matrix.fromBlocks 0 1 1 0
  have hE (u : K b) : e (star u) = star (e u) := primitiveDeckFieldEmbedding_star b z hz u
  have hES (D : Matrix (ι ⊕ ι) (ι ⊕ ι) (K b)) : e.mapMatrix Dᴴ = (e.mapMatrix D)ᴴ := by
    ext i j
    change e (star (D j i)) = star (e (D j i))
    exact hE (D j i)
  have hEH : e.mapMatrix H = Matrix.fromBlocks (e.mapMatrix A) 0 0 (-(e.mapMatrix B)) := by
    ext (i|i) (j|j) <;> simp [H]
  have hEJ : e.mapMatrix J = Matrix.fromBlocks 0 1 1 0 := by
    ext (i|i) (j|j) <;> simp [J,Matrix.one_apply]
  let Fc := e.mapMatrix F
  let Hc := e.mapMatrix H
  have hFc : Fcᴴ*Hc*Fc = e.mapMatrix J := by
    have h := congrArg e.mapMatrix hF
    simpa only [map_mul,hES,Fc,Hc,H,J] using h
  have hFcd : IsUnit Fc.det := by
    change IsUnit (e.mapMatrix F).det
    rw [← RingHom.map_det]
    exact (isUnit_iff_ne_zero.mpr hFd).map e
  have hAc : (e.mapMatrix A).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    exact (hE (A j i)).symm.trans (congrArg e (hA.apply i j))
  have hAcd : (e.mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero e).mpr hAd
  obtain ⟨G,hG,hG₁₁⟩ := complex_graph_frame (e.mapMatrix A) (e.mapMatrix B) P hAc hAcd hP
  have hG' : Gᴴ*Hc*G = e.mapMatrix J := by
    unfold Hc
    rw [hEH,hEJ]
    exact hG
  let V := G*Fc⁻¹
  have hV : Vᴴ*Hc*V = Hc := by
    calc
      _ = (Fc⁻¹)ᴴ*(Gᴴ*Hc*G)*Fc⁻¹ := by simp [V,Matrix.conjTranspose_mul,mul_assoc]
      _ = (Fc⁻¹)ᴴ*(Fcᴴ*Hc*Fc)*Fc⁻¹ := congrArg (fun Q => (Fc⁻¹)ᴴ*Q*Fc⁻¹) (hG'.trans hFc.symm)
      _ = (Fc*Fc⁻¹)ᴴ*Hc*(Fc*Fc⁻¹) := by simp [Matrix.conjTranspose_mul,mul_assoc]
      _ = Hc := by rw [Matrix.mul_nonsing_inv Fc hFcd,Matrix.conjTranspose_one,one_mul,mul_one]
  have hH : Hᴴ = H := by
    unfold H
    simp [Matrix.fromBlocks_conjTranspose,hA.eq,hB.eq]
  have hHd : H.det ≠ 0 := by
    unfold H
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_neg]
    exact mul_ne_zero hAd (mul_ne_zero (pow_ne_zero _ (by norm_num)) hBd)
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.mpr hHd
  have hHi : (H⁻¹)ᴴ = H⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv,hH]
  have hC := Mumford.HermitianDensity.unitary_in_closure e hE
    (primitiveDeckFieldEmbedding_dense b z hz) H H⁻¹ hH hHi
    (Matrix.mul_nonsing_inv H hHu) (Matrix.nonsing_inv_mul H hHu) V hV
  let f (T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) := (T*Fc).toBlocks₁₁.det
  have hf : Continuous f := by
    have hM : Continuous (fun T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ => T*Fc) := continuous_id.mul continuous_const
    have hCorner : Continuous (fun T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ => (T*Fc).toBlocks₁₁) := by
      apply continuous_matrix
      intro i j
      exact hM.matrix_elem (Sum.inl i) (Sum.inl j)
    exact hCorner.matrix_det
  have hfV : f V ≠ 0 := by
    dsimp only [f,V]
    rw [mul_assoc,Matrix.nonsing_inv_mul Fc hFcd,mul_one,hG₁₁,Matrix.det_one]
    exact one_ne_zero
  have hN : {T | f T ≠ 0} ∈ 𝓝 V := (isOpen_compl_singleton.preimage hf).mem_nhds hfV
  obtain ⟨_,hO,⟨T,hT,rfl⟩⟩ := (mem_closure_iff_nhds.mp hC) _ hN
  let W := T*F
  have hWT : Wᴴ*H*W = J := by
    have hT' : Tᴴ*H*T=H := hT
    calc
      _ = Fᴴ*(Tᴴ*H*T)*F := by simp [W,Matrix.conjTranspose_mul,mul_assoc]
      _ = J := by rw [hT']; exact hF
  have hTop : W.toBlocks₁₁.det ≠ 0 := by
    have hMap : (e.mapMatrix W).toBlocks₁₁ = e.mapMatrix W.toBlocks₁₁ := rfl
    change f (e.mapMatrix T) ≠ 0 at hO
    have hZ : (e.mapMatrix W).toBlocks₁₁.det ≠ 0 := by
      simpa only [f,W,map_mul,Fc] using hO
    rw [hMap,← RingHom.map_det] at hZ
    exact (map_ne_zero e).mp hZ
  exact primitiveHermitian_isometry_of_transversal_graph b A B W.toBlocks₁₁ W.toBlocks₂₁
    hAd hTop (graph_first_columns b A B W hWT)

#print axioms primitiveHermitian_isometry_of_split_difference

end

end MumfordUpstream.CyclicPeriodCompactCurve
