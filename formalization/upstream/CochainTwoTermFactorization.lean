import MumfordUpstream.TwoTermInitialProjection

/-! A map into a complex ending in the last retained degree factors
through the first two terms of its source. -/

namespace MumfordUpstream.TwoTermResidueSequence

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.TwoTermHypercohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {C : Type*} [Category C] [Abelian C]

private theorem twoTerm_outside_isZero {A B : C} (f : A ⟶ B) (n k : ℤ)
    (h₁ : k ≠ n - 1) (h₂ : k ≠ n) : IsZero ((twoTerm f n).obj.X k) := by
  have h : (ComplexShape.up ℤ).Rel (n - 1) n := by change n - 1 + 1 = n; omega
  exact (isZero_double_X f h k h₁ h₂).of_iso
    ((HomologicalComplex.eval C (.up ℤ) k).mapIso (twoTermDoubleIso f n).symm)

variable {A B : C} {f : A ⟶ B} {K L : CochainComplex.Plus C} (n : ℤ)
    (p : K ⟶ twoTerm f n) (b : K ⟶ L)
    (h₁ : IsIso (p.hom.f (n - 1))) (h₂ : IsIso (p.hom.f n))
    (hL : ∀ k, n < k → IsZero (L.obj.X k))

def factorThroughInitialTwoTerm : twoTerm f n ⟶ L := by
  let D := (twoTerm f n).obj
  let m (k : ℤ) : D.X k ⟶ L.obj.X k :=
    if hk : k = n - 1 then
      eqToHom (congrArg D.X hk) ≫ @inv _ _ _ _ (p.hom.f (n-1)) h₁ ≫ b.hom.f (n-1) ≫
        eqToHom (congrArg L.obj.X hk.symm)
    else if hk : k = n then
      eqToHom (congrArg D.X hk) ≫ @inv _ _ _ _ (p.hom.f n) h₂ ≫ b.hom.f n ≫
        eqToHom (congrArg L.obj.X hk.symm)
    else 0
  letI : IsIso (p.hom.f (n - 1)) := h₁
  letI : IsIso (p.hom.f n) := h₂
  refine ⟨{ f := m, comm' := ?_ }⟩
  intro i j hij
  change i + 1 = j at hij
  by_cases hi : i = n - 1
  · subst i
    have hj : j = n := by omega
    clear hij
    subst j
    have hh : n - 1 ≠ n := by omega
    have hh' : n ≠ n - 1 := by omega
    simp only [m,dif_pos rfl,dif_neg hh',dite_true,eqToHom_refl,Category.id_comp,Category.comp_id]
    letI : Epi (p.hom.f (n - 1)) := @IsIso.epi_of_iso _ _ _ _ _ h₁
    apply (cancel_epi (p.hom.f (n - 1))).mp
    simp only [Category.assoc,IsIso.hom_inv_id_assoc]
    rw [← Category.assoc (p.hom.f (n-1)),p.hom.comm (n-1) n]
    simp only [Category.assoc,IsIso.hom_inv_id_assoc]
    exact b.hom.comm (n - 1) n
  · by_cases hi' : i = n
    · exact (hL j (by omega)).eq_of_tgt _ _
    · exact (twoTerm_outside_isZero f n i hi hi').eq_of_src _ _

theorem factorThroughInitialTwoTerm_comp [K.obj.IsStrictlyGE (n-1)] :
    p ≫ factorThroughInitialTwoTerm n p b h₁ h₂ hL = b := by
  apply (CochainComplex.Plus.ι C).map_injective
  apply HomologicalComplex.Hom.ext
  funext k
  change p.hom.f k ≫ (factorThroughInitialTwoTerm n p b h₁ h₂ hL).hom.f k = b.hom.f k
  letI := h₁
  letI := h₂
  by_cases h₀ : k = n - 1
  · subst k
    simp [factorThroughInitialTwoTerm,Category.assoc,IsIso.hom_inv_id_assoc]
  · by_cases h' : k = n
    · subst k
      simp [factorThroughInitialTwoTerm,h₀,Category.assoc,IsIso.hom_inv_id_assoc]
    · by_cases hk : k < n - 1
      · exact (K.obj.isZero_of_isStrictlyGE (n-1) k hk).eq_of_src _ _
      · exact (hL k (by omega)).eq_of_tgt _ _

#print axioms factorThroughInitialTwoTerm_comp

end
end MumfordUpstream.TwoTermResidueSequence
