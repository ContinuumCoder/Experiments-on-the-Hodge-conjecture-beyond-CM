import MumfordUpstream.CubicRelativeNewtonCenter

/-! The sign on the covering coordinate preserves the same corrected Newton centers over the parameter algebra. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Mumford.CubicPlaneConfiguration

noncomputable section

set_option maxHeartbeats 1950000

variable {R : Type} [CommRing R]

def relativeDeckPolynomial (p : Fin 5) : RelativeNewtonCoordinates R →ₐ[R] RelativeNewtonCoordinates R :=
  aeval (fun i => if i = p then -X i else X i)

def relativeDeckRingHom (p : Fin 5) : RelativeNewtonCoordinates R →+* RelativeNewtonCoordinates R :=
  (relativeDeckPolynomial p).toRingHom

@[simp] theorem relativeDeckPolynomial_X (p i : Fin 5) :
    relativeDeckPolynomial (R := R) p (X i) = if i = p then -X i else X i := aeval_X _ _

theorem relativeDeckPolynomial_involutive (p : Fin 5) : Function.Involutive (relativeDeckPolynomial (R := R) p) := by
  have h : (relativeDeckPolynomial (R := R) p).comp (relativeDeckPolynomial p) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.id_apply]
    by_cases hi : i = p <;> simp [hi]
  exact DFunLike.congr_fun h

theorem relativeDeckPolynomial_constant (p : Fin 5) (r : R) :
    relativeDeckPolynomial p (C r) = C r := (relativeDeckPolynomial p).commutes r

theorem relativeDeckPolynomial_rename_branch (f : BranchPolynomial R) :
    relativeDeckPolynomial 0 (rename branchNewtonIndex f) = rename branchNewtonIndex f := by
  have h : (relativeDeckPolynomial (R := R) 0).comp (rename branchNewtonIndex) = rename branchNewtonIndex := by
    apply MvPolynomial.algHom_ext
    intro i
    change relativeDeckPolynomial 0 (rename branchNewtonIndex (X i)) = rename branchNewtonIndex (X i)
    rw [rename_X,relativeDeckPolynomial_X,ite_eq_right]
    fin_cases i <;> decide
  exact DFunLike.congr_fun h f

theorem relativeDeckPolynomial_frame
    (E : RelativeNewtonCoordinates R ≃ₐ[R] RelativeNewtonCoordinates R) (b : Fin 4 → BranchPolynomial R)
    (hz : E.toRingHom (X (Fin.last 4)) = X 0)
    (hb : ∀ i : Fin 4, E.toRingHom (X i.castSucc) = rename branchNewtonIndex (b i)) :
    (relativeDeckRingHom 0).comp E.toRingHom = E.toRingHom.comp (relativeDeckRingHom 4) := by
  have eqA : (relativeDeckPolynomial 0).comp E.toAlgHom = E.toAlgHom.comp (relativeDeckPolynomial 4) := by
    apply MvPolynomial.algHom_ext
    intro i
    change relativeDeckPolynomial 0 (E (X i)) = E (relativeDeckPolynomial 4 (X i))
    induction i using Fin.lastCases with
    | last =>
      have h₀ : relativeDeckPolynomial (R := R) 0 (X 0) = -(X 0) :=
        (relativeDeckPolynomial_X 0 0).trans (if_pos rfl)
      have h₄ : relativeDeckPolynomial (R := R) 4 (X (Fin.last 4)) = -(X (Fin.last 4)) :=
        (relativeDeckPolynomial_X 4 (Fin.last 4)).trans (if_pos rfl)
      exact (congrArg (relativeDeckPolynomial 0) hz).trans (h₀.trans
        ((congrArg Neg.neg hz.symm).trans ((E.map_neg _).symm.trans
          (congrArg E h₄.symm))))
    | cast i =>
      have hI : i.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last i
      have h₄ : relativeDeckPolynomial (R := R) 4 (X i.castSucc) = X i.castSucc :=
        (relativeDeckPolynomial_X 4 i.castSucc).trans (if_neg hI)
      have h₀ := relativeDeckPolynomial_rename_branch (b i)
      exact (congrArg (relativeDeckPolynomial 0) (hb i)).trans (h₀.trans ((hb i).symm.trans (congrArg E h₄.symm)))
  exact congrArg AlgHom.toRingHom eqA

private theorem relativeDeckPolynomial_monomial (p : Fin 5) (a : Fin 5 →₀ ℕ) :
    relativeDeckPolynomial (R := R) p (monomial a 1) =
      C (a.prod (fun i n => (if i = p then (-1 : R) else 1) ^ n)) * monomial a 1 := by
  have h (i : Fin 5) : relativeDeckPolynomial p (X i : RelativeNewtonCoordinates R) =
      C (if i = p then (-1 : R) else 1) * X i := by
    by_cases hi : i = p <;> simp [hi]
  rw [show (monomial a (1 : R)) = ∏ i ∈ a.support, X i ^ a i by
    rw [MvPolynomial.prod_X_pow]
    apply congrArg (fun d : Fin 5 →₀ ℕ => monomial d (1 : R))
    ext i
    by_cases hi : i ∈ a.support
    · simp [Finsupp.indicator_apply,hi]
    · simp [Finsupp.indicator_apply,hi,Finsupp.notMem_support_iff.mp hi]]
  simp only [map_prod,map_pow,h,mul_pow,Finsupp.prod]
  rw [Finset.prod_mul_distrib]

theorem relativeDeckPolynomial_preserves_ampleIdeal (p : Fin 5) :
    (relativeAmpleMonomialIdeal R).comap (relativeDeckPolynomial p).toRingHom = relativeAmpleMonomialIdeal R := by
  let I := relativeAmpleMonomialIdeal R
  have h : I ≤ I.comap (relativeDeckPolynomial p).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨g,rfl⟩
    let a := Finsupp.equivFunOnFinite.symm (fun j : Fin 5 => (ampleGeneratorCharacter g j).toNat)
    change relativeDeckPolynomial p (monomial a 1) ∈ I
    rw [relativeDeckPolynomial_monomial]
    exact Ideal.mul_mem_left I _ (Ideal.subset_span ⟨g,rfl⟩)
  apply le_antisymm _ h
  intro x hx
  have h' := h (show relativeDeckPolynomial p x ∈ I from hx)
  change relativeDeckPolynomial p (relativeDeckPolynomial p x) ∈ I at h'
  rwa [relativeDeckPolynomial_involutive] at h'

theorem relativeDeckPolynomial_commutes_correction (D : Fin 4 → BranchPolynomial R) :
    (relativeDeckPolynomial 0).comp (quadraticSubstitution (relativeNewtonCorrectionVector D)) =
      (quadraticSubstitution (relativeNewtonCorrectionVector D)).comp (relativeDeckPolynomial 0) := by
  let S := quadraticSubstitution (relativeNewtonCorrectionVector D)
  have h (i : Fin 5) : relativeDeckPolynomial 0 (relativeNewtonCorrectionVector D i) = relativeNewtonCorrectionVector D i := by
    fin_cases i <;> simp [relativeNewtonCorrectionVector,relativeDeckPolynomial_rename_branch]
  have hX₀ : S (X 0) = X 0 := by
    simp [S,quadraticSubstitution,relativeNewtonCorrectionVector]
  apply MvPolynomial.algHom_ext
  intro i
  change relativeDeckPolynomial 0 (S (X i)) = S (relativeDeckPolynomial 0 (X i))
  by_cases hi : i = 0
  · subst i
    rw [hX₀,relativeDeckPolynomial_X,ite_eq_left rfl,map_neg,hX₀]
  · have hX : S (X i) = X i + relativeNewtonCorrectionVector D i := aeval_X _ _
    rw [relativeDeckPolynomial_X,ite_eq_right hi,hX,map_add,relativeDeckPolynomial_X,ite_eq_right hi,h]

theorem relativeCorrectedCenter_comap_deck (D : Fin 4 → BranchPolynomial R) :
    ((relativeAmpleMonomialIdeal R).comap (quadraticSubstitution (relativeNewtonCorrectionVector D)).toRingHom).comap
      (relativeDeckPolynomial 0).toRingHom =
    (relativeAmpleMonomialIdeal R).comap (quadraticSubstitution (relativeNewtonCorrectionVector D)).toRingHom := by
  ext f
  let S := quadraticSubstitution (relativeNewtonCorrectionVector D)
  let δ := relativeDeckPolynomial (R := R) 0
  have he : δ (S f) = S (δ f) := DFunLike.congr_fun (relativeDeckPolynomial_commutes_correction D) f
  change S (δ f) ∈ relativeAmpleMonomialIdeal R ↔ S f ∈ relativeAmpleMonomialIdeal R
  rw [← he]
  change S f ∈ (relativeAmpleMonomialIdeal R).comap δ.toRingHom ↔ _
  rw [relativeDeckPolynomial_preserves_ampleIdeal]

#print axioms relativeDeckPolynomial_preserves_ampleIdeal
#print axioms relativeDeckPolynomial_commutes_correction
#print axioms relativeCorrectedCenter_comap_deck

end
end Mumford.Cubic.Toric
