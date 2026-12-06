import OAI.Analysis.DifferentialForms.Manifold.CochainAugmentation

/-! The degree-zero part of a quasi-isomorphic cochain augmentation is
the actual kernel of the first differential. -/

namespace Mumford.QuasiIsoAugmentedColumn

open CategoryTheory Limits HomologicalComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X : C} {K : CochainComplex C ℕ} (a : (CochainComplex.single₀ C).obj X ⟶ K)

theorem augmentation_d_zero : a.f 0 ≫ K.d 0 1 = 0 :=
  ((CochainComplex.fromSingle₀Equiv K X) a).property

def augmentation_isKernel [QuasiIso a] :
    IsLimit (KernelFork.ofι (a.f 0) (augmentation_d_zero a)) := by
  let S := K.sc' 0 0 1
  let z : X ⟶ S.cycles := S.liftCycles (a.f 0) (augmentation_d_zero a)
  let : IsIso z := by
    have h : QuasiIsoAt a 0 := inferInstance
    rw [CochainComplex.quasiIsoAt₀_iff] at h
    exact (ShortComplex.quasiIso_iff_isIso_liftCycles
      ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℕ) 0 0 1).map a)
      (by rfl) (by rfl) (K.shape 0 0 (by simp))).1 h
  have he : a.f 0 = z ≫ S.iCycles := (S.liftCycles_i _ _).symm
  let : Mono (a.f 0) := he.symm ▸ inferInstance
  apply KernelFork.IsLimit.ofι' (a.f 0) (augmentation_d_zero a)
  intro Y b hb
  change Y ⟶ S.X₂ at b
  change b ≫ S.g = 0 at hb
  have hza : inv z ≫ a.f 0 = S.iCycles := by
    rw [he, IsIso.inv_hom_id_assoc]
  refine ⟨S.liftCycles b hb ≫ inv z,?_⟩
  rw [Category.assoc,hza]
  exact S.liftCycles_i b hb

theorem augmentation_mono [QuasiIso a] : Mono (a.f 0) :=
  mono_of_isLimit_fork (augmentation_isKernel a)

theorem augmentation_exact [QuasiIso a] :
    (ShortComplex.mk (a.f 0) (K.d 0 1) (augmentation_d_zero a)).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (augmentation_isKernel a)

theorem positive_exact [QuasiIso a] (n : ℕ) : K.ExactAt (n+1) :=
  (quasiIsoAt_iff_exactAt a (n+1)
      (HomologicalComplex.exactAt_single_obj (ComplexShape.up ℕ) 0 X (n+1)
        (Nat.succ_ne_zero n))).1 inferInstance

#print axioms augmentation_isKernel
#print axioms augmentation_exact
#print axioms positive_exact

end
end Mumford.QuasiIsoAugmentedColumn
