import Mumford.TwoTermRealization

/-! The map out of the two-term realization is functorial in a square
of its differentials, preserving both coefficient maps. -/

namespace Mumford.TwoTermHypercohomology

open CategoryTheory CategoryTheory.Limits
open CochainComplex HomComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {C : Type*} [Category C] [Abelian C]

private def mappingConeMap {A B A' B' : CochainComplex C ℤ} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g = f ≫ b) :
    mappingCone f ⟶ mappingCone g :=
  mappingCone.desc f ((Cochain.ofHom a).comp (mappingCone.inl g) (zero_add (-1)))
    (b ≫ mappingCone.inr g) (by
      rw [δ_ofHom_comp, mappingCone.δ_inl, ← Cochain.ofHom_comp, ← Category.assoc, h,
        Category.assoc])

private abbrev sMap {A B : C} (a : A ⟶ B) (n : ℤ) := (singleFunctor C n).map a

private theorem square_sMap {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'} (a : A ⟶ A') (b : B ⟶ B')
    (h : a ≫ g = f ≫ b) (n : ℤ) : sMap a n ≫ sMap g n = sMap f n ≫ sMap b n := by
  simpa only [Functor.map_comp] using congrArg (sMap · n) h

/-- The map of the two bounded-below complexes induced by a commutative
square of the two differentials. -/
def mapTwoTermFiltered {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g = f ≫ b) (n : ℤ) :
    twoTerm f n ⟶ twoTerm g n :=
  (CochainComplex.Plus.fullyFaithfulι C).preimage
    (mappingConeMap (sMap a n) (sMap b n) (square_sMap a b h n))

private theorem toCochainComplex_inl {A B : C} (f : A ⟶ B) (n : ℤ) (K : CochainComplex C ℤ)
    (u : A ⟶ K.X (n - 1)) (v : B ⟶ K.X n)
    (hc : u ≫ K.d (n - 1) n = f ≫ v) (hz : v ≫ K.d n (n+1) = 0)
    (i j : ℤ) (hij : i + (-1) = j) :
    (mappingCone.inl (sMap f n)).v i j hij ≫ (toCochainComplex f n K u v hc hz).f j =
      (Cochain.fromSingleMk u (by omega)).v i j hij := by
  unfold toCochainComplex
  exact mappingCone.inl_v_desc_f _ _ _ _ i j hij

private theorem toCochainComplex_inr {A B : C} (f : A ⟶ B) (n : ℤ) (K : CochainComplex C ℤ)
    (u : A ⟶ K.X (n - 1)) (v : B ⟶ K.X n)
    (hc : u ≫ K.d (n - 1) n = f ≫ v) (hz : v ≫ K.d n (n+1) = 0) (i : ℤ) :
    (mappingCone.inr (sMap f n)).f i ≫ (toCochainComplex f n K u v hc hz).f i =
      (Cocycle.fromSingleMk v (add_zero n) (n+1) rfl hz).homOf.f i := by
  unfold toCochainComplex
  exact mappingCone.inr_f_desc_f _ _ _ _ i

/-- Composing the induced square map with a realization preserves its
original coefficient maps. -/
theorem mapTwoTermFiltered_toCochainComplex
    {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g = f ≫ b) (n : ℤ) (K : CochainComplex C ℤ)
    (u : A' ⟶ K.X (n - 1)) (v : B' ⟶ K.X n)
    (hv : u ≫ K.d (n - 1) n = g ≫ v) (hz : v ≫ K.d n (n + 1) = 0) :
    (CochainComplex.Plus.ι C).map (mapTwoTermFiltered a b h n) ≫
      toCochainComplex g n K u v hv hz =
    toCochainComplex f n K (a ≫ u) (b ≫ v)
      (by simp only [Category.assoc, hv]; rw [← Category.assoc a g, h, Category.assoc])
      (by simp only [Category.assoc, hz, comp_zero]) := by
  let μ := mappingConeMap (sMap a n) (sMap b n) (square_sMap a b h n)
  have hμ : (CochainComplex.Plus.ι C).map (mapTwoTermFiltered a b h n) = μ :=
    (CochainComplex.Plus.fullyFaithfulι C).map_preimage _
  rw [hμ]
  apply HomologicalComplex.Hom.ext
  funext i
  apply mappingCone.ext_from (sMap f n) (i+1) i rfl
  · have hi : i + 1 + (-1) = i := by omega
    simp only [HomologicalComplex.comp_f, ← Category.assoc, μ, mappingConeMap,
      mappingCone.inl_v_desc_f]
    rw [Cochain.comp_v _ _ (zero_add (-1)) (i+1) (i+1) i (by omega) hi]
    simp only [Cochain.ofHom_v, Category.assoc, toCochainComplex_inl]
    rw [Cochain.fromSingleMk_precomp, Cochain.comp_v _ _ (zero_add (-1)) (i+1) (i+1) i (by omega) hi,
      Cochain.ofHom_v]
  · simp only [HomologicalComplex.comp_f, ← Category.assoc, μ, mappingConeMap,
      mappingCone.inr_f_desc_f, toCochainComplex_inr]
    simp only [Category.assoc, toCochainComplex_inr]
    have hc := Cocycle.fromSingleMk_precomp b v (add_zero n) (n+1) rfl hz
    have he := congrArg (fun (z : Cocycle ((singleFunctor C n).obj B) K 0) => z.val.v i i (add_zero i)) hc
    change (Cocycle.fromSingleMk (b ≫ v) (add_zero n) (n+1) rfl
        (by simp only [Category.assoc, hz, comp_zero])).homOf.f i =
      ((Cochain.ofHom (sMap b n)).comp (Cocycle.fromSingleMk v (add_zero n) (n+1) rfl hz).val
        (zero_add 0)).v i i (add_zero i) at he
    rw [Cochain.comp_v _ _ (zero_add 0) i i i (by omega) (by omega), Cochain.ofHom_v] at he
    exact he.symm

#print axioms mapTwoTermFiltered_toCochainComplex

end

end Mumford.TwoTermHypercohomology

