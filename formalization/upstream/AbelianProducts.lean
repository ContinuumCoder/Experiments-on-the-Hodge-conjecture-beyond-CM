import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Products

/-! # Products and crossed pairing maps in the Mumford construction

The products are formed in schemes over `Spec ℂ` with their actual abelian
group structures. The two arguments of each of the ten pairings in
Example 4.1 can be selected by an algebraic morphism to a product of two
copies of its abelian factor.
-/

namespace Mumford.AbelianProducts

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Products.CM.Abelian

/-- The product of `n + 1` complex abelian varieties. -/
def finiteProduct : (n : ℕ) → (Fin (n + 1) → AbelianVariety) → AbelianVariety
  | 0, A => A 0
  | n + 1, A => abelianProduct (A 0) (finiteProduct n fun i => A i.succ)

def factorProjection : (n : ℕ) → (A : Fin (n + 1) → AbelianVariety) →
    ∀ i, (finiteProduct n A).toOver ⟶ (A i).toOver
  | 0, A => Fin.cases (𝟙 (A 0).toOver) (fun i => Fin.elim0 i)
  | n + 1, A => Fin.cases (fst _ _) fun i => snd _ _ ≫ factorProjection n (fun j => A j.succ) i

set_option backward.isDefEq.respectTransparency false in
/-- The projections are the actual categorical product projections. -/
def finiteProductIsLimit : (n : ℕ) → (A : Fin (n + 1) → AbelianVariety) →
    IsLimit (Fan.mk (finiteProduct n A).toOver (factorProjection n A))
  | 0, A => by
    refine Fan.IsLimit.mk _ (fun S => S.proj 0) ?_ ?_
    · intro S i
      refine Fin.cases ?_ (fun j => Fin.elim0 j) i
      change S.proj 0 ≫ 𝟙 (A 0).toOver = S.proj 0
      simp
    · intro S f hf
      have h : f ≫ 𝟙 (A 0).toOver = S.proj 0 := hf 0
      change f = S.proj 0
      exact (Category.comp_id f).symm.trans h
  | n + 1, A => by
    let tailLimit := finiteProductIsLimit n (fun j : Fin (n + 1) => A j.succ)
    let f (S : Fan fun j => (A j).toOver) :=
      tailLimit.lift (Fan.mk S.pt fun j : Fin (n + 1) => S.proj j.succ)
    refine Fan.IsLimit.mk _ (fun S => lift (S.proj 0) (f S)) ?_ ?_
    · intro S i
      refine Fin.cases ?_ (fun j => ?_) i
      · change lift (S.proj 0) (f S) ≫ fst _ _ = S.proj 0
        simp
      · have h := tailLimit.fac (Fan.mk S.pt fun k : Fin (n + 1) => S.proj k.succ)
          (Discrete.mk j)
        change lift (S.proj 0) (f S) ≫
          (snd _ _ ≫ factorProjection n (fun k => A k.succ) j) = S.proj j.succ
        rw [← Category.assoc, lift_snd]
        exact h
    · intro S g hg
      apply CartesianMonoidalCategory.hom_ext
      · have h : g ≫ fst _ _ = S.proj 0 := hg 0
        rw [lift_fst]
        exact h
      · apply tailLimit.hom_ext
        intro j
        change (g ≫ snd _ _) ≫ factorProjection n (fun k => A k.succ) j.as =
          (lift (S.proj 0) (f S) ≫ snd _ _) ≫ factorProjection n (fun k => A k.succ) j.as
        rw [lift_snd]
        have hj : g ≫ (snd _ _ ≫ factorProjection n (fun k => A k.succ) j.as) = S.proj j.as.succ :=
          hg j.as.succ
        exact ((Category.assoc g (snd _ _) (factorProjection n (fun k => A k.succ) j.as)).trans hj).trans
          (tailLimit.fac (Fan.mk S.pt fun k : Fin (n + 1) => S.proj k.succ) j).symm

/-- Select or repeat factors by a map of their indices. -/
def reindexProduct (n m : ℕ) (A : Fin (n + 1) → AbelianVariety)
    (φ : Fin (m + 1) → Fin (n + 1)) :
    (finiteProduct n A).toOver ⟶ (finiteProduct m (A ∘ φ)).toOver :=
  (finiteProductIsLimit m (A ∘ φ)).lift (Fan.mk _ fun i => factorProjection n A (φ i))

theorem reindexProduct_proj (n m : ℕ) (A : Fin (n + 1) → AbelianVariety)
    (φ : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1)) :
    reindexProduct n m A φ ≫ factorProjection m (A ∘ φ) i = factorProjection n A (φ i) :=
  (finiteProductIsLimit m (A ∘ φ)).fac _ (Discrete.mk i)

/-- The three sixfold factors and the two elliptic factors in a single
normalized exterior cube. -/
def auxiliaryFactor (B E : AbelianVariety) (j : Fin 5) : AbelianVariety :=
  if (j : ℕ) < 3 then B else E

def auxiliaryProduct (B E : AbelianVariety) : AbelianVariety := finiteProduct 4 (auxiliaryFactor B E)

/-- Four copies of the geometric source of the exterior cube. -/
def fourAuxiliaryProduct (B E : AbelianVariety) : AbelianVariety :=
  fourProduct (fun _ => auxiliaryProduct B E)

def auxiliaryProjection (B E : AbelianVariety) (i : Fin 4) (j : Fin 5) :
    (fourAuxiliaryProduct B E).toOver ⟶ (auxiliaryFactor B E j).toOver :=
  fourProjection (fun _ => auxiliaryProduct B E) i ≫ factorProjection 4 (auxiliaryFactor B E) j

/-- The `k`-th positive slot is paired with a negative slot, optionally
interchanging the two. The last two labels have the fixed elliptic pairing. -/
def negativeSlot (pattern : Fin 3 → Bool) (j : Fin 5) (k : Fin 2) : Fin 4 :=
  Fin.natAdd 2 (if h : (j : ℕ) < 3 then
      if pattern ⟨j, h⟩ then Equiv.swap 0 1 k else k
    else k)

/-- The actual morphism selecting the two arguments of one divisor pairing.
There are five choices of label and two positive slots. -/
def pairMap (B E : AbelianVariety) (pattern : Fin 3 → Bool) (j : Fin 5) (k : Fin 2) :
    (fourAuxiliaryProduct B E).toOver ⟶
      (abelianProduct (auxiliaryFactor B E j) (auxiliaryFactor B E j)).toOver :=
  lift (auxiliaryProjection B E (Fin.castAdd 2 k) j)
    (auxiliaryProjection B E (negativeSlot pattern j k) j)

end

#print axioms reindexProduct_proj
#print axioms pairMap

end Mumford.AbelianProducts
