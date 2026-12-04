import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Isomorphisms

/-! The exterior-algebra Koszul identity for a split normal
differential, with contraction in its chosen basis direction. -/

namespace Mumford.Cubic

open Module Set.powersetCard

noncomputable section
set_option maxHeartbeats 4500000

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder ι]

private def wedgeSingleton (i : ι) : Set.powersetCard ι 1 :=
  ⟨{i},by simp⟩

private def wedgeIndex (s : Finset ι) : Set.powersetCard ι s.card :=
  ⟨s,rfl⟩

private theorem wedgeSingleton_disjoint (i : ι) (s : Finset ι) (h : i ∉ s) :
    Disjoint (wedgeSingleton i).val (wedgeIndex s).val := by
  simpa [wedgeSingleton,wedgeIndex] using h

private def normalWedgeSign (i : ι) (s : Finset ι) (h : i ∉ s) : ℤˣ :=
  (Set.powersetCard.permOfDisjoint (wedgeSingleton_disjoint i s h)).sign

private theorem normalWedgeSign_congr (i : ι) {s t : Finset ι} (h : s = t) (hs : i ∉ s) (ht : i ∉ t) :
    normalWedgeSign i s hs = normalWedgeSign i t ht := by
  subst t
  rfl

private theorem exteriorBasis_single (b : Basis ι R M) (i : ι) :
    b.ExteriorAlgebra ({i} : Finset ι) = ExteriorAlgebra.ι R (b i) := by
  rw [show ({i} : Finset ι) = (wedgeSingleton i).val from rfl,ExteriorAlgebra.basis_apply_powersetCard]
  let e := Set.powersetCard.ofFinEmbEquiv.symm (wedgeSingleton i)
  have he : e (0 : Fin 1) = i := by
    have hmem : e (0 : Fin 1) ∈ Set.powersetCard.ofFinEmbEquiv e := by
      rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
      exact ⟨0,rfl⟩
    change e (0 : Fin 1) ∈ Set.powersetCard.ofFinEmbEquiv
      (Set.powersetCard.ofFinEmbEquiv.symm (wedgeSingleton i)) at hmem
    rw [Equiv.apply_symm_apply] at hmem
    exact Finset.mem_singleton.mp hmem
  rw [ExteriorAlgebra.ιMulti_family,ExteriorAlgebra.ιMulti_succ_apply]
  simp [e,he]

private theorem normal_mul_basis_absent (b : Basis ι R M) (i : ι) (s : Finset ι) (h : i ∉ s) :
    ExteriorAlgebra.ι R (b i) * b.ExteriorAlgebra s =
      normalWedgeSign i s h • b.ExteriorAlgebra (insert i s) := by
  rw [← exteriorBasis_single b i]
  simpa only [normalWedgeSign,wedgeSingleton,wedgeIndex,Set.powersetCard.coe_disjUnion,
    Finset.disjUnion_eq_union,Finset.singleton_union] using
    ExteriorAlgebra.basis_mul_of_disjoint b (wedgeSingleton i) (wedgeIndex s) (wedgeSingleton_disjoint i s h)

private theorem normal_mul_basis_present (b : Basis ι R M) (i : ι) (s : Finset ι) (h : i ∈ s) :
    ExteriorAlgebra.ι R (b i) * b.ExteriorAlgebra s = 0 := by
  rw [← exteriorBasis_single b i]
  apply ExteriorAlgebra.basis_mul_of_not_disjoint b (wedgeSingleton i) (wedgeIndex s)
  simpa [wedgeSingleton,wedgeIndex] using h

def normalContraction (b : Basis ι R M) (i : ι) : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  b.ExteriorAlgebra.constr R fun s =>
    if i ∈ s then (normalWedgeSign i (s.erase i) (Finset.notMem_erase i s))⁻¹ • b.ExteriorAlgebra (s.erase i)
    else 0

private theorem normalContraction_basis_absent (b : Basis ι R M) (i : ι) (s : Finset ι) (h : i ∉ s) :
    normalContraction b i (b.ExteriorAlgebra s) = 0 := by
  simp [normalContraction,h]

private theorem normalContraction_basis_present (b : Basis ι R M) (i : ι) (s : Finset ι) (h : i ∈ s) :
    normalContraction b i (b.ExteriorAlgebra s) =
      (normalWedgeSign i (s.erase i) (Finset.notMem_erase i s))⁻¹ • b.ExteriorAlgebra (s.erase i) := by
  simp [normalContraction,h]

theorem normalContraction_homotopy (b : Basis ι R M) (i : ι) (w : ExteriorAlgebra R M) :
    ExteriorAlgebra.ι R (b i) * normalContraction b i w +
      normalContraction b i (ExteriorAlgebra.ι R (b i) * w) = w := by
  let e := LinearMap.mulLeft R (ExteriorAlgebra.ι R (b i))
  let c := normalContraction b i
  have h : e.comp c + c.comp e = LinearMap.id := by
    apply b.ExteriorAlgebra.ext
    intro s
    change ExteriorAlgebra.ι R (b i) * normalContraction b i (b.ExteriorAlgebra s) +
      normalContraction b i (ExteriorAlgebra.ι R (b i) * b.ExteriorAlgebra s) = _
    by_cases hi : i ∈ s
    · rw [normalContraction_basis_present b i s hi,normal_mul_basis_present b i s hi,map_zero,add_zero,
        mul_smul_comm,normal_mul_basis_absent b i (s.erase i) (Finset.notMem_erase i s),
        smul_smul,inv_mul_cancel,one_smul,Finset.insert_erase hi]
      rfl
    · have hC (z : ℤˣ) (x : ExteriorAlgebra R M) :
          normalContraction b i (z • x) = z • normalContraction b i x := by
        simpa only [Units.smul_def] using map_zsmul (normalContraction b i) z.val x
      have hErase : (insert i s).erase i = s := Finset.erase_insert hi
      have hSign := normalWedgeSign_congr i hErase (Finset.notMem_erase i (insert i s)) hi
      rw [normalContraction_basis_absent b i s hi,mul_zero,zero_add,normal_mul_basis_absent b i s hi,
        hC,normalContraction_basis_present b i (insert i s) (Finset.mem_insert_self i s),
        hSign,hErase,smul_smul,mul_inv_cancel,one_smul]
      rfl
  exact LinearMap.congr_fun h w

theorem normalWedge_closed (b : Basis ι R M) (i : ι) (w : ExteriorAlgebra R M)
    (h : ExteriorAlgebra.ι R (b i) * w = 0) :
    ExteriorAlgebra.ι R (b i) * normalContraction b i w = w := by
  have hh := normalContraction_homotopy b i w
  rwa [h,map_zero,add_zero] at hh

theorem normalWedge_kills_pullback {N : Type*} [AddCommGroup N] [Module R N]
    (b : Basis ι R M) (i : ι) (f : M →ₗ[R] N) (hf : f (b i) = 0)
    (w : ExteriorAlgebra R M) (h : ExteriorAlgebra.ι R (b i) * w = 0) :
    ExteriorAlgebra.map f w = 0 := by
  rw [← normalWedge_closed b i w h,map_mul,ExteriorAlgebra.map_apply_ι,hf,map_zero,zero_mul]

theorem normalContraction_homogeneous [Fintype ι] (b : Basis ι R M) (i : ι) (q : ℕ)
    (w : ⋀[R]^(q+1) M) : normalContraction b i w.val ∈ ⋀[R]^q M := by
  let bQ := b.exteriorPower (q+1)
  have hW : w.val = ∑ s, bQ.repr w s • (bQ s).val := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using congrArg Subtype.val (bQ.sum_repr w).symm
  rw [hW,map_sum]
  apply Submodule.sum_mem
  intro s _
  rw [map_smul]
  apply Submodule.smul_mem
  change normalContraction b i (b.exteriorPower (q+1) s).val ∈ ⋀[R]^q M
  rw [← ExteriorAlgebra.basis_eq_coe_basis]
  by_cases hs : i ∈ s.val
  · rw [normalContraction_basis_present b i s.val hs]
    have hCard : (s.val.erase i).card = q := by
      rw [Finset.card_erase_of_mem hs,Set.powersetCard.card_eq s]
      omega
    let t : Set.powersetCard ι q := ⟨s.val.erase i,hCard⟩
    change (normalWedgeSign i _ (Finset.notMem_erase i s.val))⁻¹ • b.ExteriorAlgebra t.val ∈ ⋀[R]^q M
    rw [ExteriorAlgebra.basis_eq_coe_basis b t,Units.smul_def, ← Int.cast_smul_eq_zsmul R]
    exact Submodule.smul_mem _ _ (b.exteriorPower q t).property
  · rw [normalContraction_basis_absent b i s.val hs]
    exact Submodule.zero_mem _

def normalContractionDegree [Fintype ι] (b : Basis ι R M) (i : ι) (q : ℕ) :
    (⋀[R]^(q+1) M) →ₗ[R] (⋀[R]^q M) :=
  ((normalContraction b i).comp (⋀[R]^(q+1) M).subtype).codRestrict _
    (normalContraction_homogeneous b i q)

private def eraseNormal (b : Basis ι R M) (i : ι) : M →ₗ[R] M :=
  LinearMap.id - (b.coord i).smulRight (b i)

private theorem eraseNormal_basis (b : Basis ι R M) (i j : ι) :
    eraseNormal b i (b j) = if j = i then 0 else b j := by
  by_cases hj : j = i
  · subst j
    simp [eraseNormal,Basis.coord_apply]
  · simp [eraseNormal,Basis.coord_apply,Finsupp.single_apply,hj]

private theorem eraseNormal_exteriorBasis (b : Basis ι R M) (i : ι) (s : Finset ι) :
    ExteriorAlgebra.map (eraseNormal b i) (b.ExteriorAlgebra s) =
      if i ∈ s then 0 else b.ExteriorAlgebra s := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm (wedgeIndex s)
  have hRange (j : ι) : j ∈ Set.range e ↔ j ∈ s := by
    rw [← Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
    change j ∈ Set.powersetCard.ofFinEmbEquiv
      (Set.powersetCard.ofFinEmbEquiv.symm (wedgeIndex s)) ↔ _
    rw [Equiv.apply_symm_apply]
    rfl
  have hb : b.ExteriorAlgebra s = ExteriorAlgebra.ιMulti R s.card (fun j => b (e j)) :=
    ExteriorAlgebra.basis_apply_powersetCard b (wedgeIndex s)
  rw [hb,ExteriorAlgebra.map_apply_ιMulti]
  by_cases hi : i ∈ s
  · rw [if_pos hi]
    obtain ⟨j,hj⟩ := (hRange i).mpr hi
    exact (ExteriorAlgebra.ιMulti R s.card).map_coord_zero j (by simp [Function.comp_apply,hj,eraseNormal_basis])
  · rw [if_neg hi]
    congr 1
    funext j
    have hj : e j ≠ i := fun h => hi ((hRange i).mp ⟨j,h⟩)
    simp [Function.comp_apply,eraseNormal_basis,hj]

private theorem normalWedge_map_eraseNormal (b : Basis ι R M) (i : ι) (w : ExteriorAlgebra R M) :
    ExteriorAlgebra.ι R (b i) * ExteriorAlgebra.map (eraseNormal b i) w =
      ExteriorAlgebra.ι R (b i) * w := by
  let l := LinearMap.mulLeft R (ExteriorAlgebra.ι R (b i))
  have he : l.comp (ExteriorAlgebra.map (eraseNormal b i)).toLinearMap = l := by
    apply b.ExteriorAlgebra.ext
    intro s
    change ExteriorAlgebra.ι R (b i) * ExteriorAlgebra.map (eraseNormal b i) (b.ExteriorAlgebra s) = _
    rw [eraseNormal_exteriorBasis]
    by_cases hi : i ∈ s
    · rw [if_pos hi,mul_zero]
      exact (normal_mul_basis_present b i s hi).symm
    · rw [if_neg hi]
      rfl
  exact LinearMap.congr_fun he w

theorem normalWedge_eq_zero_of_exteriorMap_eq_zero {N : Type*} [AddCommGroup N] [Module R N]
    (b : Basis ι R M) (i : ι) (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (hKer : LinearMap.ker f = Submodule.span R {b i})
    (w : ExteriorAlgebra R M) (hw : ExteriorAlgebra.map f w = 0) :
    ExteriorAlgebra.ι R (b i) * w = 0 := by
  let p := eraseNormal b i
  have hp : LinearMap.ker f ≤ LinearMap.ker p := by
    rw [hKer]
    apply Submodule.span_le.mpr
    rintro _ rfl
    exact (eraseNormal_basis b i i).trans (if_pos rfl)
  let t := (LinearMap.ker f).liftQ p hp
  let s : N →ₗ[R] M := t.comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap
  have hs : s.comp f = p := by
    ext x
    change t ((f.quotKerEquivOfSurjective hf).symm (f x)) = p x
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  rw [← normalWedge_map_eraseNormal b i w]
  change ExteriorAlgebra.ι R (b i) * ExteriorAlgebra.map p w = 0
  rw [← hs, ← ExteriorAlgebra.map_comp_map f s,AlgHom.comp_apply,hw,map_zero,mul_zero]

#print axioms normalContraction_homotopy
#print axioms normalWedge_kills_pullback
#print axioms normalContraction_homogeneous
#print axioms normalWedge_eq_zero_of_exteriorMap_eq_zero

end
end Mumford.Cubic
