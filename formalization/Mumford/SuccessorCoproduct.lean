import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Fin.SuccPred

/-! # A coproduct with its first factor displayed separately -/

namespace Mumford.SuccessorCoproduct

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C] [HasBinaryBiproducts C]
variable {n : ℕ}

def splitFirst (S : Fin (n+1) → C) : (∐ S) ≅ S 0 ⊞ (∐ (S ∘ Fin.succ)) where
  hom := Sigma.desc (Fin.cases biprod.inl (fun j => Sigma.ι (S ∘ Fin.succ) j ≫ biprod.inr))
  inv := biprod.desc (Sigma.ι S 0) (Sigma.desc fun j : Fin n => Sigma.ι S j.succ)
  hom_inv_id := by
    apply Sigma.hom_ext
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Sigma.ι_comp_desc_assoc, Fin.cases_zero, biprod.inl_desc, Category.comp_id]
    · rw [Sigma.ι_comp_desc_assoc, Fin.cases_succ, Category.assoc, biprod.inr_desc,
        Sigma.ι_comp_desc, Category.comp_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Sigma.ι_comp_desc, Fin.cases_zero, Category.comp_id]
    · rw [biprod.inr_desc_assoc, Category.comp_id]
      apply Sigma.hom_ext
      intro j
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Fin.cases_succ]

@[reassoc] theorem ι_zero_splitFirst (S : Fin (n+1) → C) :
    Sigma.ι S 0 ≫ (splitFirst S).hom = biprod.inl := by
  rw [splitFirst, Sigma.ι_comp_desc, Fin.cases_zero]

@[reassoc] theorem ι_succ_splitFirst (S : Fin (n+1) → C) (j : Fin n) :
    Sigma.ι S j.succ ≫ (splitFirst S).hom = Sigma.ι (S ∘ Fin.succ) j ≫ biprod.inr := by
  rw [splitFirst, Sigma.ι_comp_desc, Fin.cases_succ]

#print axioms splitFirst

end

end Mumford.SuccessorCoproduct
