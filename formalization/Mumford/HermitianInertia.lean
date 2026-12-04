import Mathlib.Analysis.Matrix.Spectrum

/-! Complex Hermitian Gram comparison from the positive inertia
index of nonsingular matrices. -/

namespace Mumford

open Matrix
open scoped Matrix

noncomputable section

private theorem positive_filter_eq_of_card_eq {n : ℕ} {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b)
    (h : (Finset.univ.filter (fun i => 0 < a i)).card =
      (Finset.univ.filter (fun i => 0 < b i)).card) :
    Finset.univ.filter (fun i => 0 < a i) = Finset.univ.filter (fun i => 0 < b i) := by
  let S := Finset.univ.filter (fun i => 0 < a i)
  let T := Finset.univ.filter (fun i => 0 < b i)
  change S = T
  by_cases hST : S ⊆ T
  · exact Finset.eq_of_subset_of_card_le hST h.ge
  · obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp hST
    have hA : 0 < a i := (Finset.mem_filter.mp hi).2
    have hB : ¬ 0 < b i := fun hp => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
    have hTS : T ⊆ S := by
      intro j hj
      have hj' : 0 < b j := (Finset.mem_filter.mp hj).2
      have hji : j ≤ i := le_of_not_gt fun he => hB (hj'.trans_le (hb he.le))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA.trans_le (ha hji)⟩
    exact (Finset.eq_of_subset_of_card_le hTS h.le).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem eigenvalue_ne_zero (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (hAd : A.det ≠ 0) (i : ι) :
    hA.eigenvalues i ≠ 0 := by
  rw [hA.det_eq_prod_eigenvalues] at hAd
  intro he
  have hi := Finset.prod_ne_zero_iff.mp hAd i (Finset.mem_univ _)
  exact hi (by rw [he]; rfl)

/-- Two nonsingular complex Hermitian matrices with the same number
of positive eigenvalues are congruent. The matrix is built by rescaling
the ordered eigenvectors. -/
theorem complexHermitian_congruent_of_equal_positive_inertia
    (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAd : A.det ≠ 0) (hBd : B.det ≠ 0)
    (hPos : (Finset.univ.filter (fun i => 0 < hA.eigenvalues₀ i)).card =
      (Finset.univ.filter (fun i => 0 < hB.eigenvalues₀ i)).card) :
    ∃ P : Matrix ι ι ℂ, P.det ≠ 0 ∧ Pᴴ*B*P = A := by
  have hSame := positive_filter_eq_of_card_eq hA.eigenvalues₀_antitone hB.eigenvalues₀_antitone hPos
  have hSign (i : ι) : 0 < hA.eigenvalues i ↔ 0 < hB.eigenvalues i := by
    unfold Matrix.IsHermitian.eigenvalues
    have hs := Finset.ext_iff.mp hSame ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hs
  have hRatio (i : ι) : 0 < hA.eigenvalues i/hB.eigenvalues i := by
    by_cases h : 0 < hA.eigenvalues i
    · exact div_pos h ((hSign i).mp h)
    · have hb : ¬ 0 < hB.eigenvalues i := fun h' => h ((hSign i).mpr h')
      exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp h) (eigenvalue_ne_zero A hA hAd i))
        (lt_of_le_of_ne (not_lt.mp hb) (eigenvalue_ne_zero B hB hBd i))
  let d (i : ι) : ℂ := (Real.sqrt (hA.eigenvalues i/hB.eigenvalues i) : ℝ)
  let D := Matrix.diagonal d
  let L := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let R := Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ))
  have hDstar : Dᴴ=D := by
    unfold D
    rw [Matrix.diagonal_conjTranspose]
    apply congrArg Matrix.diagonal
    funext i
    exact Complex.conj_ofReal _
  have hD : Dᴴ*R*D=L := by
    rw [hDstar]
    unfold D R L
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    have h : Real.sqrt (hA.eigenvalues i/hB.eigenvalues i) * hB.eigenvalues i *
        Real.sqrt (hA.eigenvalues i/hB.eigenvalues i) = hA.eigenvalues i := by
      calc
        _ = Real.sqrt (hA.eigenvalues i/hB.eigenvalues i)^2*hB.eigenvalues i := by ring
        _ = _ := by rw [Real.sq_sqrt (hRatio i).le,div_mul_cancel₀ _ (eigenvalue_ne_zero B hB hBd i)]
    dsimp only [d]
    exact_mod_cast h
  let UA : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let UB : Matrix ι ι ℂ := hB.eigenvectorUnitary
  have hdiagA : A = UA*L*UAᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply,UA,L,Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal,Function.comp_def] using hA.spectral_theorem
  have hdiagB : UBᴴ*B*UB = R := by
    simpa only [Unitary.conjStarAlgAut_star_apply,UB,R,Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal,Function.comp_def] using hB.conjStarAlgAut_star_eigenvectorUnitary
  let P := UB*D*UAᴴ
  have he : Pᴴ*B*P=A := by
    calc
      _ = UA*(Dᴴ*(UBᴴ*B*UB)*D)*UAᴴ := by
        simp [P,Matrix.conjTranspose_mul,mul_assoc]
      _ = _ := by rw [hdiagB,hD]; exact hdiagA.symm
  have hPd : P.det ≠ 0 := by
    intro he₀
    have h := congrArg Matrix.det he
    simp only [Matrix.det_mul,he₀,mul_zero] at h
    exact hAd h.symm
  exact ⟨P,hPd,he⟩

private theorem spectral_quadratic_value (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (x : ι → ℂ) :
    let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
    let w := Uᴴ *ᵥ x
    (star x ⬝ᵥ (A *ᵥ x)).re = ∑ i, hA.eigenvalues i * Complex.normSq (w i) := by
  intro U w
  let D := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hD : A = U*D*Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply,U,D,Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal,Function.comp_def] using hA.spectral_theorem
  have hw : star w = star x ᵥ* U := by
    simp [w,Matrix.star_mulVec]
  calc
    _ = (star x ⬝ᵥ (U *ᵥ (D *ᵥ w))).re := by rw [hD,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    _ = (star w ⬝ᵥ (D *ᵥ w)).re := by rw [Matrix.dotProduct_mulVec,← hw]
    _ = _ := by
      simp only [dotProduct,D,Matrix.mulVec_diagonal,← Complex.reCLM_apply,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (star (w i)*((hA.eigenvalues i : ℂ)*w i)).re = _
      have h : star (w i)*((hA.eigenvalues i : ℂ)*w i) =
          (hA.eigenvalues i : ℂ)*(w i*star (w i)) := by ring
      rw [h,show star (w i) = (starRingEnd ℂ) (w i) by rfl,Complex.mul_conj]
      simp [Complex.mul_re]

private theorem dimension_le_signed_inertia (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (s : ℝ) (W : Submodule ℂ (ι → ℂ))
    (hW : ∀ x ∈ W, x ≠ 0 → 0 < s*(star x ⬝ᵥ (A *ᵥ x)).re) :
    Module.finrank ℂ W ≤ (Finset.univ.filter (fun i => 0 < s*hA.eigenvalues₀ i)).card := by
  let S := Finset.univ.filter (fun i => 0 < s*hA.eigenvalues₀ i)
  let r : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let J := Uᴴ.mulVecLin
  let f : W →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun x j => J x.val (r j.val)
      map_add' := by intro x y; funext j; simp [map_add]
      map_smul' := by intro a x; funext j; simp [map_smul] }
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    suffices hxe : x = 0 by rw [hxe]; exact Submodule.zero_mem _
    by_contra hne
    have hnv : x.val ≠ 0 := fun h => hne (Subtype.ext h)
    have hfx : f x = 0 := hx
    let w := J x.val
    have hPos := hW x.val x.property hnv
    have hEval : (star x.val ⬝ᵥ (A *ᵥ x.val)).re = ∑ i, hA.eigenvalues i * Complex.normSq (w i) :=
      spectral_quadratic_value A hA x.val
    rw [hEval,Finset.mul_sum] at hPos
    have hNonpos (i : ι) : s*(hA.eigenvalues i*Complex.normSq (w i)) ≤ 0 := by
      by_cases hi : 0 < s*hA.eigenvalues i
      · have hMem : r.symm i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
        have he := congrFun hfx ⟨r.symm i,hMem⟩
        change w (r (r.symm i)) = 0 at he
        rw [Equiv.apply_symm_apply] at he
        simp [he]
      · rw [← mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (Complex.normSq_nonneg _)
    exact (not_lt_of_ge (Finset.sum_nonpos (fun i _ => hNonpos i))) hPos
  have he := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi_fintype] at he
  simpa only [Module.finrank_self,Finset.sum_const,smul_eq_mul,mul_one,
    Finset.card_univ,Fintype.card_coe] using he

/-- Definite subspaces of complementary total dimension determine the
positive inertia index of the actual complex Gram matrix. -/
theorem complexHermitian_positive_inertia_of_definite_subspaces
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (hAd : A.det ≠ 0)
    (Wpos Wneg : Submodule ℂ (ι → ℂ))
    (hPos : ∀ x ∈ Wpos, x ≠ 0 → 0 < (star x ⬝ᵥ (A *ᵥ x)).re)
    (hNeg : ∀ x ∈ Wneg, x ≠ 0 → (star x ⬝ᵥ (A *ᵥ x)).re < 0)
    (hDim : Module.finrank ℂ Wpos + Module.finrank ℂ Wneg = Fintype.card ι) :
    (Finset.univ.filter (fun i => 0 < hA.eigenvalues₀ i)).card = Module.finrank ℂ Wpos := by
  have hpos := dimension_le_signed_inertia A hA 1 Wpos (by simpa using hPos)
  have hneg := dimension_le_signed_inertia A hA (-1) Wneg (by simpa using hNeg)
  simp only [one_mul] at hpos
  have hne (i : Fin (Fintype.card ι)) : hA.eigenvalues₀ i ≠ 0 := by
    let r : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
    have hh := eigenvalue_ne_zero A hA hAd (r i)
    change hA.eigenvalues₀ (r.symm (r i)) ≠ 0 at hh
    simpa only [Equiv.symm_apply_apply] using hh
  have he : Finset.univ.filter (fun i => 0 < (-1:ℝ)*hA.eigenvalues₀ i) =
      Finset.univ.filter (fun i => ¬ 0 < hA.eigenvalues₀ i) := by
    apply Finset.filter_congr
    intro i _
    simp only [neg_one_mul,neg_pos,not_lt]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (hne i)⟩
  rw [he] at hneg
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i => 0 < hA.eigenvalues₀ i)
  simp only [Finset.card_univ,Fintype.card_fin] at hcard
  omega

/-- Definite subspaces of matching dimensions give an explicit complex
congruence between the nonsingular Gram matrices. -/
theorem complexHermitian_congruent_of_matching_definite_subspaces
    (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAd : A.det ≠ 0) (hBd : B.det ≠ 0)
    (Apos Aneg Bpos Bneg : Submodule ℂ (ι → ℂ))
    (hApos : ∀ x ∈ Apos, x ≠ 0 → 0 < (star x ⬝ᵥ (A *ᵥ x)).re)
    (hAneg : ∀ x ∈ Aneg, x ≠ 0 → (star x ⬝ᵥ (A *ᵥ x)).re < 0)
    (hBpos : ∀ x ∈ Bpos, x ≠ 0 → 0 < (star x ⬝ᵥ (B *ᵥ x)).re)
    (hBneg : ∀ x ∈ Bneg, x ≠ 0 → (star x ⬝ᵥ (B *ᵥ x)).re < 0)
    (hAdim : Module.finrank ℂ Apos + Module.finrank ℂ Aneg = Fintype.card ι)
    (hBdim : Module.finrank ℂ Bpos + Module.finrank ℂ Bneg = Fintype.card ι)
    (hdim : Module.finrank ℂ Apos = Module.finrank ℂ Bpos) :
    ∃ P : Matrix ι ι ℂ, P.det ≠ 0 ∧ Pᴴ*B*P = A := by
  have hAi := complexHermitian_positive_inertia_of_definite_subspaces A hA hAd Apos Aneg hApos hAneg hAdim
  have hBi := complexHermitian_positive_inertia_of_definite_subspaces B hB hBd Bpos Bneg hBpos hBneg hBdim
  exact complexHermitian_congruent_of_equal_positive_inertia A B hA hB hAd hBd
    (hAi.trans (hdim.trans hBi.symm))

/-- The coordinates with a prescribed sign give a definite subspace of
the corresponding dimension after an invertible Gram change. -/
theorem complexHermitian_definite_subspace_of_real_diagonal
    (A T : Matrix ι ι ℂ) (hTd : T.det ≠ 0) (d : ι → ℝ) (s : ℝ)
    (hA : A = Tᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * T) :
    ∃ W : Submodule ℂ (ι → ℂ),
      Module.finrank ℂ W = (Finset.univ.filter (fun i => 0 < s*d i)).card ∧
      ∀ x ∈ W, x ≠ 0 → 0 < s*(star x ⬝ᵥ (A *ᵥ x)).re := by
  let S := Finset.univ.filter (fun i => 0 < s*d i)
  let u : (S → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun x i => if hi : i ∈ S then x ⟨i,hi⟩ else 0
      map_add' := by intro x y; ext i; by_cases hi : i ∈ S <;> simp [hi]
      map_smul' := by intro a x; ext i; by_cases hi : i ∈ S <;> simp [hi] }
  have hui : Function.Injective u := by
    intro x y h
    funext j
    simpa only [u,LinearMap.coe_mk,AddHom.coe_mk,dif_pos j.property] using congrFun h j.val
  have hTu : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hTd)
  let e := LinearEquiv.ofBijective T.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hTu,Matrix.mulVec_surjective_iff_isUnit.mpr hTu⟩
  let f := e.symm.toLinearMap.comp u
  have hfi : Function.Injective f := e.symm.injective.comp hui
  refine ⟨f.range,?_ ,?_⟩
  · rw [LinearMap.finrank_range_of_inj hfi,Module.finrank_pi_fintype]
    simp only [Module.finrank_self,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,Fintype.card_coe]
    rfl
  · intro x hx hn
    obtain ⟨a,rfl⟩ := hx
    have he : T *ᵥ f a = u a := e.apply_symm_apply _
    have hVal : (star (f a) ⬝ᵥ (A *ᵥ f a)).re =
        ∑ i, d i * Complex.normSq (u a i) := by
      rw [hA,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
      rw [← Matrix.star_mulVec,he]
      simp only [dotProduct,Matrix.mulVec_diagonal,← Complex.reCLM_apply,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (star (u a i)*((d i : ℂ)*u a i)).re = _
      have h : star (u a i)*((d i : ℂ)*u a i) = (d i : ℂ)*(u a i*(starRingEnd ℂ) (u a i)) := by
        rw [starRingEnd_apply]
        ring
      rw [h,Complex.mul_conj]
      simp [Complex.mul_re]
    rw [hVal,Finset.mul_sum]
    have hNonneg (i : ι) : 0 ≤ s * (d i * Complex.normSq (u a i)) := by
      by_cases hi : i ∈ S
      · rw [← mul_assoc]
        exact mul_nonneg ((Finset.mem_filter.mp hi).2.le) (Complex.normSq_nonneg _)
      · have hzero : u a i = 0 := by change dite (i ∈ S) (fun h => a ⟨i,h⟩) _ = _; rw [dif_neg hi]
        simp [hzero]
    have hn' : a ≠ 0 := fun h => hn (by rw [h,map_zero])
    obtain ⟨j,hj⟩ : ∃ j : S, a j ≠ 0 := by
      by_contra! h
      exact hn' (funext h)
    have hj' : u a j.val = a j := by
      change dite (j.val ∈ S) (fun h => a ⟨j.val,h⟩) _ = _
      rw [dif_pos j.property]
    have hjPos : 0 < s * (d j.val * Complex.normSq (u a j.val)) := by
      rw [hj',← mul_assoc]
      exact mul_pos (Finset.mem_filter.mp j.property).2 (Complex.normSq_pos.mpr hj)
    exact Finset.sum_pos' (fun i _ => hNonneg i) ⟨j.val,Finset.mem_univ _,hjPos⟩

#print axioms complexHermitian_congruent_of_equal_positive_inertia
#print axioms complexHermitian_positive_inertia_of_definite_subspaces
#print axioms complexHermitian_congruent_of_matching_definite_subspaces
#print axioms complexHermitian_definite_subspace_of_real_diagonal

end

end Mumford
