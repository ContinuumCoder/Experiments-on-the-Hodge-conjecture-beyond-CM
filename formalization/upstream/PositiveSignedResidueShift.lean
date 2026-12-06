import MumfordUpstream.SignedResidueCochainSequence

/-! The signed nonnegative residue placement gives the usual shift by
minus one after extension to bounded-below integer cochains. -/

namespace MumfordUpstream.SignedResidueCochainSequence

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MumfordUpstream.PositiveCochainDerivedDirectImage
open scoped ZeroObject

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

variable {C : Type*} [Category C] [Abelian C] (K : CochainComplex C ℕ)

private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev J := (K.extend E)⟦(-1 : ℤ)⟧
private abbrev L := (shiftedResidue K).extend E
private abbrev k (n : ℕ) := ((n+1 : ℕ) : ℤ)

private theorem embed (n : ℕ) : E.f n = (n : ℤ) := by simp [E,ComplexShape.embeddingUpIntGE]

def positiveShiftedResidueSourceRead (n : ℕ) : (J K).X (k n) ≅ K.X n :=
  K.extendXIso E (i := n) (i' := k n + (-1 : ℤ)) (by
    rw [embed]
    dsimp [k]
    omega)

def positiveShiftedResidueTargetRead (n : ℕ) : (L K).X (k n) ≅ K.X n :=
  (shiftedResidue K).extendXIso E (embed (n+1))

private def rawReadAt (i : ℤ) (n : ℕ) (h : k n = i) : (J K).X i ≅ (L K).X i := by
  subst i
  exact positiveShiftedResidueSourceRead K n ≪≫ (positiveShiftedResidueTargetRead K n).symm

private theorem rawReadAt_eq (i : ℤ) (n m : ℕ) (hn : k n = i) (hm : k m = i) :
    rawReadAt K i n hn = rawReadAt K i m hm := by
  have h : n = m := by dsimp [k] at hn hm; omega
  subst m
  rfl

private def rawComponent (i : ℤ) : (J K).X i ⟶ (L K).X i := by
  classical
  exact if h : ∃ n : ℕ, k n = i then (rawReadAt K i h.choose h.choose_spec).hom else 0

private theorem rawComponent_at (n : ℕ) :
    rawComponent K (k n) = (positiveShiftedResidueSourceRead K n).hom ≫ (positiveShiftedResidueTargetRead K n).inv := by
  classical
  have h : ∃ m : ℕ, k m = k n := ⟨n,rfl⟩
  rw [rawComponent,dite_eq_left h]
  rw [rawReadAt_eq K (k n) h.choose n h.choose_spec rfl]
  rfl

private theorem sourceRead_d (n : ℕ) :
    (J K).d (k n) (k (n+1)) =
      (positiveShiftedResidueSourceRead K n).hom ≫ (-K.d n (n+1)) ≫ (positiveShiftedResidueSourceRead K (n+1)).inv := by
  have h₁ : E.f n = k n + (-1 : ℤ) := by rw [embed]; dsimp [k]; omega
  have h₂ : E.f (n+1) = k (n+1) + (-1 : ℤ) := by rw [embed]; dsimp [k]; omega
  rw [CochainComplex.shiftFunctor_obj_d',show (-1 : ℤ).negOnePow = -1 by decide,
    K.extend_d_eq E h₁ h₂]
  change (-1 : ℤˣ) • ((positiveShiftedResidueSourceRead K n).hom ≫ K.d n (n+1) ≫ (positiveShiftedResidueSourceRead K (n+1)).inv) = _
  simp only [Units.neg_smul,one_smul,Preadditive.comp_neg,Preadditive.neg_comp]

private theorem targetRead_d (n : ℕ) :
    (L K).d (k n) (k (n+1)) =
      (positiveShiftedResidueTargetRead K n).hom ≫ (-K.d n (n+1)) ≫ (positiveShiftedResidueTargetRead K (n+1)).inv := by
  have h := (shiftedResidue K).extend_d_eq E
    (show E.f (n+1) = k n from embed (n+1)) (show E.f (n+2) = k (n+1) from embed (n+2))
  rw [shiftedResidue_d_succ] at h
  exact h

private theorem sourceZero (i : ℤ) (hi : i < 1) : IsZero ((J K).X i) := by
  change IsZero ((K.extend E).X (i + (-1 : ℤ)))
  apply K.isZero_extend_X E
  intro n
  rw [embed]
  omega

private theorem targetZero (i : ℤ) (hi : i < 1) : IsZero ((L K).X i) := by
  by_cases h : i = 0
  · subst i
    exact (isZero_zero C).of_iso ((shiftedResidue K).extendXIso E (i := 0) (i' := 0) (embed 0))
  · apply (shiftedResidue K).isZero_extend_X E
    intro n
    rw [embed]
    omega

private def rawShiftMap : J K ⟶ L K where
  f := rawComponent K
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases hi : 1 ≤ i
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = k n := ⟨(i-1).toNat, by dsimp [k]; omega⟩
      have hj : j = k (n+1) := by dsimp [k] at *; omega
      subst j
      change rawComponent K (k n) ≫ (L K).d (k n) (k (n+1)) =
        (J K).d (k n) (k (n+1)) ≫ rawComponent K (k (n+1))
      rw [rawComponent_at,rawComponent_at,sourceRead_d,targetRead_d]
      simp only [Category.assoc,Iso.inv_hom_id_assoc]
    · exact (sourceZero K i (by omega)).eq_of_src _ _

private theorem rawShiftMap_isIso : IsIso (rawShiftMap K) := by
  let h (i : ℤ) : IsIso ((rawShiftMap K).f i) := by
    by_cases hi : 1 ≤ i
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = k n := ⟨(i-1).toNat, by dsimp [k]; omega⟩
      change IsIso (rawComponent K (k n))
      rw [rawComponent_at]
      infer_instance
    · exact (sourceZero K i (by omega)).isIso (targetZero K i (by omega)) _
  exact HomologicalComplex.Hom.isIso_of_components (rawShiftMap K)

/-- Normalize the signed analytic third term by the genuine
cohomological shift on the ordinary strict complex. -/
def positiveShiftedResidueIso :
    (positiveComplex K)⟦(-1 : ℤ)⟧ ≅ positiveComplex (shiftedResidue K) := by
  let I := CochainComplex.Plus.ι C
  let e : ((positiveComplex K)⟦(-1 : ℤ)⟧).obj ≅ J K :=
    (I.commShiftIso (-1 : ℤ)).app (positiveComplex K)
  let : IsIso (rawShiftMap K) := rawShiftMap_isIso K
  let f : (positiveComplex K)⟦(-1 : ℤ)⟧ ⟶ positiveComplex (shiftedResidue K) :=
    (CochainComplex.Plus.fullyFaithfulι C).preimage (e.hom ≫ rawShiftMap K)
  let : IsIso (I.map f) := by
    rw [(CochainComplex.Plus.fullyFaithfulι C).map_preimage]
    infer_instance
  let : IsIso f := isIso_of_reflects_iso f I
  exact asIso f

theorem positiveShiftedResidueIso_hom_f (n : ℕ) :
    (positiveShiftedResidueIso K).hom.hom.f (k n) =
      (((CochainComplex.Plus.ι C).commShiftIso (-1 : ℤ)).app (positiveComplex K)).hom.f (k n) ≫
        (positiveShiftedResidueSourceRead K n).hom ≫ (positiveShiftedResidueTargetRead K n).inv := by
  let I := CochainComplex.Plus.ι C
  let e : ((positiveComplex K)⟦(-1 : ℤ)⟧).obj ≅ J K :=
    (I.commShiftIso (-1 : ℤ)).app (positiveComplex K)
  let f : (positiveComplex K)⟦(-1 : ℤ)⟧ ⟶ positiveComplex (shiftedResidue K) :=
    (CochainComplex.Plus.fullyFaithfulι C).preimage (e.hom ≫ rawShiftMap K)
  change (I.map f).f (k n) = _
  have h : I.map f = e.hom ≫ rawShiftMap K :=
    (CochainComplex.Plus.fullyFaithfulι C).map_preimage _
  rw [h,HomologicalComplex.comp_f,show (rawShiftMap K).f (k n) = rawComponent K (k n) from rfl,
    rawComponent_at]

#print axioms positiveShiftedResidueIso
#print axioms positiveShiftedResidueIso_hom_f

/-- An endomorphism of the closed coefficient complex induces the same
endomorphism on its signed residue placement. -/
def shiftedResidueEndomorphism (m : K ⟶ K) : shiftedResidue K ⟶ shiftedResidue K where
  f
    | 0 => 0
    | n+1 => m.f n
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    cases i with
    | zero => rw [shiftedResidue_d_zero,comp_zero,zero_comp]
    | succ i =>
      rw [shiftedResidue_d_succ]
      change m.f i ≫ (-K.d i (i+1)) = (-K.d i (i+1)) ≫ m.f (i+1)
      rw [Preadditive.comp_neg,Preadditive.neg_comp,m.comm]

private theorem rawShiftMap_natural (m : K ⟶ K) :
    ((extendMap m E)⟦(-1 : ℤ)⟧') ≫ rawShiftMap K =
      rawShiftMap K ≫ extendMap (shiftedResidueEndomorphism K m) E := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : 1 ≤ i
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = k n := ⟨(i-1).toNat, by dsimp [k]; omega⟩
    have h₁ : E.f n = k n + (-1 : ℤ) := by rw [embed]; dsimp [k]; omega
    have h₂ : E.f (n+1) = k n := embed (n+1)
    change (extendMap m E).f (k n + (-1 : ℤ)) ≫ rawComponent K (k n) =
      rawComponent K (k n) ≫ (extendMap (shiftedResidueEndomorphism K m) E).f (k n)
    rw [rawComponent_at,extendMap_f m E h₁,extendMap_f (shiftedResidueEndomorphism K m) E h₂]
    change ((positiveShiftedResidueSourceRead K n).hom ≫ m.f n ≫
        (positiveShiftedResidueSourceRead K n).inv) ≫
        ((positiveShiftedResidueSourceRead K n).hom ≫ (positiveShiftedResidueTargetRead K n).inv) =
      ((positiveShiftedResidueSourceRead K n).hom ≫ (positiveShiftedResidueTargetRead K n).inv) ≫
        ((positiveShiftedResidueTargetRead K n).hom ≫ m.f n ≫ (positiveShiftedResidueTargetRead K n).inv)
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
  · exact (sourceZero K i (by omega)).eq_of_src _ _

theorem positiveShiftedResidueIso_natural (m : K ⟶ K) :
    (positiveComplexMap m)⟦(-1 : ℤ)⟧' ≫ (positiveShiftedResidueIso K).hom =
      (positiveShiftedResidueIso K).hom ≫ positiveComplexMap (shiftedResidueEndomorphism K m) := by
  let I := CochainComplex.Plus.ι C
  let s := (I.commShiftIso (-1 : ℤ)).hom
  let a := positiveComplexMap m
  let b := positiveComplexMap (shiftedResidueEndomorphism K m)
  let d := rawShiftMap K
  have h : I.map (positiveShiftedResidueIso K).hom = s.app (positiveComplex K) ≫ d :=
    (CochainComplex.Plus.fullyFaithfulι C).map_preimage _
  have hn : I.map (a⟦(-1 : ℤ)⟧') ≫ s.app (positiveComplex K) =
      s.app (positiveComplex K) ≫ (extendMap m E)⟦(-1 : ℤ)⟧' := s.naturality a
  apply I.map_injective
  have ht : (extendMap m E)⟦(-1 : ℤ)⟧' ≫ d = d ≫ I.map b :=
    rawShiftMap_natural K m
  rw [I.map_comp,I.map_comp,h,← Category.assoc,hn,Category.assoc,ht,Category.assoc]

#print axioms positiveShiftedResidueIso_natural

end
end MumfordUpstream.SignedResidueCochainSequence
