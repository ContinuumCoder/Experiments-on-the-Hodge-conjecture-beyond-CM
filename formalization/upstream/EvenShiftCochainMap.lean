import Mathlib.Algebra.Homology.Embedding.Extend

/-! # Adjacent-degree data for a cochain map of degree minus two -/

namespace MumfordUpstream.EvenShiftCochainMap

open CategoryTheory HomologicalComplex
open CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The nonnegative source complex placed in degrees beginning at −2.
The ordinary cohomological shift has the same differential because two is even. -/
def sourceEmbedding : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun n => (n : ℤ) - 2)
    (by intro a b h; change (a : ℤ) - 2 = (b : ℤ) - 2 at h; omega)
    (by intro a b; change a + 1 = b ↔ (a : ℤ) - 2 + 1 = (b : ℤ) - 2; omega)

private abbrev targetEmbedding := ComplexShape.embeddingUpNat

variable {A : Type*} [Category A] [HasZeroObject A] [Preadditive A]
  (K L : CochainComplex A ℕ)
  (m : ∀ n : ℕ, K.X (2 + n) ⟶ L.X n)

private theorem sourceEmbedding_here (n : ℕ) : sourceEmbedding.f (2 + n) = (n : ℤ) := by
  change ((2 + n : ℕ) : ℤ) - 2 = _
  omega

private def component (i : ℤ) : (K.extend sourceEmbedding).X i ⟶ (L.extend targetEmbedding).X i :=
  if h : 0 ≤ i then
    let n := i.toNat
    let hi : (n : ℤ) = i := Int.toNat_of_nonneg h
    (K.extendXIso sourceEmbedding ((sourceEmbedding_here n).trans hi)).hom ≫
      m n ≫ (L.extendXIso targetEmbedding hi).inv
  else 0

private theorem component_nonnegative (n : ℕ) :
    component K L m n = (K.extendXIso sourceEmbedding (sourceEmbedding_here n)).hom ≫
      m n ≫ (L.extendXIso targetEmbedding (rfl : targetEmbedding.f n = (n : ℤ))).inv := by
  simp only [component, Int.natCast_nonneg, dite_true, Int.toNat_natCast]

private theorem component_negative (i : ℤ) (hi : i < 0) : component K L m i = 0 := by
  simp only [component, not_le.mpr hi, dite_false]

/-- The adjacent-degree identities, including the source boundary in
degree −1, give the complete shifted cochain map. -/
def ofComponents
    (hm : ∀ n : ℕ, K.d (2 + n) (2 + (n + 1)) ≫ m (n + 1) = m n ≫ L.d n (n + 1))
    (hzero : K.d 1 2 ≫ m 0 = 0) :
    K.extend sourceEmbedding ⟶ L.extend targetEmbedding where
  f := component K L m
  comm' i j hij := by
    change i + 1 = j at hij
    have H (n : ℕ) :
        component K L m (n : ℤ) ≫ (L.extend targetEmbedding).d (n : ℤ) ((n + 1 : ℕ) : ℤ) =
        (K.extend sourceEmbedding).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ≫
          component K L m ((n + 1 : ℕ) : ℤ) := by
      rw [component_nonnegative, component_nonnegative,
        K.extend_d_eq sourceEmbedding (sourceEmbedding_here n) (sourceEmbedding_here (n + 1))]
      have hL : (L.extend targetEmbedding).d (n : ℤ) ((n + 1 : ℕ) : ℤ) = _ :=
        L.extend_d_eq targetEmbedding (rfl : targetEmbedding.f n = (n : ℤ))
          (rfl : targetEmbedding.f (n + 1) = ((n + 1 : ℕ) : ℤ))
      rw [hL]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      simpa only [Category.assoc] using congrArg (fun f =>
        (K.extendXIso sourceEmbedding (sourceEmbedding_here n)).hom ≫ f ≫
          (L.extendXIso targetEmbedding (rfl : targetEmbedding.f (n + 1) = ((n + 1 : ℕ) : ℤ))).inv)
        (hm n).symm
    by_cases hi : 0 ≤ i
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨i.toNat, (Int.toNat_of_nonneg hi).symm⟩
      have hn' : j = ((n + 1 : ℕ) : ℤ) := by omega
      subst j
      exact H n
    · by_cases hj : 0 ≤ j
      · have hs : i = -1 := by omega
        have ht : j = 0 := by omega
        subst i j
        have h1 : sourceEmbedding.f 1 = -1 := rfl
        have h2 : sourceEmbedding.f 2 = (0 : ℤ) := rfl
        have h0 : component K L m (0 : ℤ) =
            (K.extendXIso sourceEmbedding h2).hom ≫ m 0 ≫
              (L.extendXIso targetEmbedding (rfl : targetEmbedding.f 0 = (0 : ℤ))).inv :=
          component_nonnegative K L m 0
        rw [h0, component_negative K L m (-1) (by omega),
          K.extend_d_eq sourceEmbedding h1 h2, zero_comp]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc (K.d 1 2),
          hzero, zero_comp, comp_zero]
      · rw [component_negative K L m i (by omega), component_negative K L m j (by omega),
          zero_comp, comp_zero]

theorem ofComponents_f (hm : ∀ n : ℕ, K.d (2 + n) (2 + (n + 1)) ≫ m (n + 1) = m n ≫ L.d n (n + 1))
    (hzero : K.d 1 2 ≫ m 0 = 0) (n : ℕ) :
    (ofComponents K L m hm hzero).f n = (K.extendXIso sourceEmbedding (sourceEmbedding_here n)).hom ≫
      m n ≫ (L.extendXIso targetEmbedding (rfl : targetEmbedding.f n = (n : ℤ))).inv :=
  component_nonnegative K L m n

#print axioms ofComponents_f

end

end MumfordUpstream.EvenShiftCochainMap
