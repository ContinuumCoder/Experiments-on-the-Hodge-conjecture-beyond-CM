import MumfordUpstream.PurePolarizationFromPositivePieces
import MumfordUpstream.RationalPositivePairing
import MumfordUpstream.LefschetzProjection

/-! A primitive polarizing form in weight four extends across a Tate
complement using a positive rational pairing on the Lefschetz target. -/

namespace MumfordUpstream.PureHodgeTransport

open Module
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

def pullbackRationalPairing (B : LinearMap.BilinForm ℚ W) (f : V →ₗ[ℚ] W) :
    LinearMap.BilinForm ℚ V where
  toFun x := (B (f x)).comp f
  map_add' x y := by ext z; simp
  map_smul' a x := by ext z; simp

theorem pullbackRationalPairing_baseChange (B : LinearMap.BilinForm ℚ W) (f : V →ₗ[ℚ] W)
    (x y : ℂ ⊗[ℚ] V) :
    (pullbackRationalPairing B f).baseChange ℂ x y =
      B.baseChange ℂ (f.baseChange ℂ x) (f.baseChange ℂ y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | tmul c y => simp [pullbackRationalPairing,LinearMap.BilinForm.baseChange_tmul,LinearMap.baseChange_tmul]
    | add y z hy hz => simp only [map_add,hy,hz]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]

theorem pullbackRationalPairing_symm (B : LinearMap.BilinForm ℚ W) (f : V →ₗ[ℚ] W)
    (hB : B.IsSymm) : (pullbackRationalPairing B f).IsSymm :=
  ⟨fun x y => hB.eq (f x) (f y)⟩

variable {I : Type*} [Fintype I] (b : Basis I ℚ W) (H : Pure V 4)
  (P : LinearMap.BilinForm ℚ V) (d : V →ₗ[ℚ] V) (M : V →ₗ[ℚ] W)
  (phase : ℕ × ℕ → ℂ)

private def form (i : Bool) : LinearMap.BilinForm ℚ V :=
  if i then pullbackRationalPairing (rationalDotProduct b) M else pullbackRationalPairing P d

private theorem complement_projector (hTate : ∀ i : ℕ × ℕ, i ≠ (2,2) →
    ∀ x ∈ H.piece i.1 i.2, M.baseChange ℂ x = 0) (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] V) :
    M.baseChange ℂ (pureProjector H i x) = if i = (2,2) then M.baseChange ℂ x else 0 := by
  by_cases h : i = (2,2)
  · subst i
    rw [if_pos rfl]
    have hp (j : ℕ × ℕ) (y : ℂ ⊗[ℚ] V) (hy : y ∈ H.piece j.1 j.2) :
        M.baseChange ℂ (pureProjector H (2,2) y) = M.baseChange ℂ y := by
      by_cases hj : j = (2,2)
      · subst j
        rw [pureProjector_apply_of_mem H (2,2) hy]
      · rw [pureProjector_apply_of_mem_ne H hy hj, map_zero, hTate j hj y hy]
    let S (j : ℕ × ℕ) := H.piece j.1 j.2
    have hx : x ∈ ⨆ j, S j :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top S).mp H.isInternal |>.2 ▸ Submodule.mem_top
    apply Submodule.iSup_induction S (motive := fun y =>
      M.baseChange ℂ (pureProjector H (2,2) y) = M.baseChange ℂ y) hx
    · exact hp
    · simp only [map_zero]
    · intro u v hu hv
      rw [map_add,map_add,map_add,hu,hv]
  · rw [if_neg h]
    exact hTate i h _ (pureProjector_mem H i x)

/-- The primitive form and a rational dot product on the Tate image
together give the polarization needed for pure Hodge strictness. -/
def purePolarizationOfTateComplement
    (hP : P.IsSymm)
    (hAdj : ∀ i x y, P.baseChange ℂ (pureProjector H i x) y =
      P.baseChange ℂ x (pureProjector H i.swap y))
    (hD : ∀ i x, d.baseChange ℂ (pureProjector H i x) = pureProjector H i (d.baseChange ℂ x))
    (hKer : ∀ x, M.baseChange ℂ (d.baseChange ℂ x) = 0)
    (hSeparate : ∀ x, d.baseChange ℂ x = 0 → M.baseChange ℂ x = 0 → x = 0)
    (hTate : ∀ i : ℕ × ℕ, i ≠ (2,2) → ∀ x ∈ H.piece i.1 i.2, M.baseChange ℂ x = 0)
    (hPhase : phase (2,2) = 1)
    (hPrimitive : ∀ (i : ℕ × ℕ) {x : ℂ ⊗[ℚ] V}, x ∈ H.piece i.1 i.2 →
      M.baseChange ℂ x = 0 → x ≠ 0 → 0 < (phase i * P.baseChange ℂ (conjugate V x) x).re) :
    PurePolarization H := by
  apply purePolarizationOfPositivePieces H (form b P d M) phase
  · intro i
    cases i
    · exact pullbackRationalPairing_symm P d hP
    · exact pullbackRationalPairing_symm _ M (rationalDotProduct_symm b)
  · intro i k x y
    cases i
    · change (pullbackRationalPairing P d).baseChange ℂ (pureProjector H k x) y =
        (pullbackRationalPairing P d).baseChange ℂ x (pureProjector H k.swap y)
      rw [pullbackRationalPairing_baseChange,pullbackRationalPairing_baseChange,hD,hD,hAdj]
    · change (pullbackRationalPairing (rationalDotProduct b) M).baseChange ℂ (pureProjector H k x) y =
        (pullbackRationalPairing (rationalDotProduct b) M).baseChange ℂ x (pureProjector H k.swap y)
      rw [pullbackRationalPairing_baseChange,pullbackRationalPairing_baseChange,
        complement_projector H M hTate,complement_projector H M hTate]
      by_cases hk : k = (2,2)
      · subst k
        rfl
      · have hs : k.swap ≠ (2,2) := fun e => hk (by simpa using congrArg Prod.swap e)
        rw [if_neg hk,if_neg hs,map_zero,LinearMap.zero_apply,map_zero]
  · intro i k x hx
    cases i
    · change 0 ≤ (phase k * (pullbackRationalPairing P d).baseChange ℂ (conjugate V x) x).re
      rw [pullbackRationalPairing_baseChange,baseChange_conjugate]
      by_cases h : d.baseChange ℂ x = 0
      · simp only [h,map_zero,mul_zero,Complex.zero_re,le_refl]
      · apply le_of_lt (hPrimitive k _ (hKer x) h)
        have he := hD k x
        rw [pureProjector_apply_of_mem H k hx] at he
        exact he.symm ▸ pureProjector_mem H k (d.baseChange ℂ x)
    · change 0 ≤ (phase k * (pullbackRationalPairing (rationalDotProduct b) M).baseChange ℂ (conjugate V x) x).re
      rw [pullbackRationalPairing_baseChange,baseChange_conjugate]
      by_cases hk : k = (2,2)
      · subst k
        rw [hPhase,one_mul]
        exact rationalDotProduct_conjugate_nonneg b _
      · simp only [hTate k hk x hx,map_zero,mul_zero,Complex.zero_re,le_refl]
  · intro k x hx hx0
    by_cases hd : d.baseChange ℂ x = 0
    · have hMx : M.baseChange ℂ x ≠ 0 := fun hm => hx0 (hSeparate x hd hm)
      have hk : k = (2,2) := by by_contra h; exact hMx (hTate k h x hx)
      subst k
      refine ⟨true,?_⟩
      change 0 < (phase (2,2) * (pullbackRationalPairing (rationalDotProduct b) M).baseChange ℂ (conjugate V x) x).re
      rw [pullbackRationalPairing_baseChange,baseChange_conjugate,hPhase,one_mul]
      exact rationalDotProduct_conjugate_pos b hMx
    · refine ⟨false,?_⟩
      change 0 < (phase k * (pullbackRationalPairing P d).baseChange ℂ (conjugate V x) x).re
      rw [pullbackRationalPairing_baseChange,baseChange_conjugate]
      apply hPrimitive k _ (hKer x) hd
      have he := hD k x
      rw [pureProjector_apply_of_mem H k hx] at he
      exact he.symm ▸ pureProjector_mem H k (d.baseChange ℂ x)

#print axioms purePolarizationOfTateComplement

section Lefschetz

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

def purePolarizationOfTateLefschetz (L : U →ₗ[ℚ] V) (hLM : Function.Bijective (M.comp L))
    (hL : ∀ y, L.baseChange ℂ y ∈ H.piece 2 2)
    (hM : ∀ i : ℕ × ℕ, i ≠ (2,2) → ∀ x ∈ H.piece i.1 i.2, M.baseChange ℂ x = 0)
    (hP : P.IsSymm)
    (hAdj : ∀ i x y, P.baseChange ℂ (pureProjector H i x) y =
      P.baseChange ℂ x (pureProjector H i.swap y))
    (hPhase : phase (2,2) = 1)
    (hPrimitive : ∀ (i : ℕ × ℕ) {x : ℂ ⊗[ℚ] V}, x ∈ H.piece i.1 i.2 →
      M.baseChange ℂ x = 0 → x ≠ 0 → 0 < (phase i * P.baseChange ℂ (conjugate V x) x).re) :
    PurePolarization H := by
  let e := Mumford.LefschetzProjection.projection L M hLM
  let d := LinearMap.id - e
  let inverse := (LinearEquiv.ofBijective (M.comp L) hLM).symm.toLinearMap
  have he (x : ℂ ⊗[ℚ] V) :
      e.baseChange ℂ x = L.baseChange ℂ (inverse.baseChange ℂ (M.baseChange ℂ x)) := by
    simp only [e,Mumford.LefschetzProjection.projection,LinearMap.baseChange_comp,LinearMap.comp_apply,inverse]
  have he_comm (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] V) :
      e.baseChange ℂ (pureProjector H i x) = pureProjector H i (e.baseChange ℂ x) := by
    have hE : e.baseChange ℂ x ∈ H.piece 2 2 := he x ▸ hL _
    rw [he (pureProjector H i x),complement_projector H M hM]
    by_cases hi : i = (2,2)
    · subst i
      simp only [pureProjector_apply_of_mem H (2,2) hE]
      exact (he x).symm
    · rw [if_neg hi,map_zero,map_zero,pureProjector_apply_of_mem_ne H hE (Ne.symm hi)]
  have hd (x : ℂ ⊗[ℚ] V) : d.baseChange ℂ x = x - e.baseChange ℂ x := by
    simp only [d,LinearMap.baseChange_sub,LinearMap.baseChange_id,LinearMap.sub_apply,LinearMap.id_apply]
  have hMe : M.comp e = M := by
    ext x
    exact Mumford.LefschetzProjection.raise_projection L M hLM x
  refine purePolarizationOfTateComplement b H P d M phase hP hAdj ?_ ?_ ?_ hM hPhase hPrimitive
  · intro i x
    rw [hd,he_comm,hd,map_sub]
  · intro x
    have h := LinearMap.congr_fun (congrArg (LinearMap.baseChange ℂ) hMe) x
    rw [LinearMap.baseChange_comp,LinearMap.comp_apply] at h
    rw [hd,map_sub,h,sub_self]
  · intro x hdx hMx
    rwa [hd,he,hMx,map_zero,map_zero,sub_zero] at hdx

#print axioms purePolarizationOfTateLefschetz

end Lefschetz

end
end MumfordUpstream.PureHodgeTransport
