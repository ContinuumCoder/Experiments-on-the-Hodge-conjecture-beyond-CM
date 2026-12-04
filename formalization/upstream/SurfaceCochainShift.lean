import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-! # Degree-four maps of nonnegative cochain complexes -/

namespace MumfordUpstream.SurfaceCochainShift

open CategoryTheory HomologicalComplex CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev E := ComplexShape.embeddingUpNat

variable {A : Type*} [Category A] [HasZeroObject A] [Preadditive A]
  (K L : CochainComplex A ℕ) (m : ∀ n, K.X n ⟶ L.X (4 + n))

private def componentOfIndex (i : ℤ) (n : ℕ) (h : ((4 + n : ℕ) : ℤ) = i) :
    ((K.extend E)⟦(-4 : ℤ)⟧).X i ⟶ (L.extend E).X i :=
  have h₁ : E.f n = i + (-4 : ℤ) := by
    change (n : ℤ) = i + (-4 : ℤ)
    omega
  (K.extendXIso E h₁).hom ≫ m n ≫ (L.extendXIso E h).inv

private theorem componentOfIndex_eq (i : ℤ) (n n' : ℕ)
    (h : ((4 + n : ℕ) : ℤ) = i) (h' : ((4 + n' : ℕ) : ℤ) = i) :
    componentOfIndex K L m i n h = componentOfIndex K L m i n' h' := by
  have he : n = n' := by omega
  subst n'
  rfl

private def component (i : ℤ) : ((K.extend E)⟦(-4 : ℤ)⟧).X i ⟶ (L.extend E).X i := by
  classical
  exact if hi : ∃ n : ℕ, ((4 + n : ℕ) : ℤ) = i then
    componentOfIndex K L m i hi.choose hi.choose_spec
  else 0

private theorem component_at (n : ℕ) :
    component K L m ((4 + n : ℕ) : ℤ) =
      (K.extendXIso E (i' := ((4 + n : ℕ) : ℤ) + (-4 : ℤ)) (i := n) (by
        change (n : ℤ) = ((4 + n : ℕ) : ℤ) + (-4 : ℤ)
        omega)).hom ≫
      m n ≫ (L.extendXIso E (rfl : E.f (4 + n) = ((4 + n : ℕ) : ℤ))).inv := by
  classical
  have h : ∃ k : ℕ, ((4 + k : ℕ) : ℤ) = ((4 + n : ℕ) : ℤ) := ⟨n, rfl⟩
  unfold component
  rw [dite_eq_left h]
  exact componentOfIndex_eq K L m _ h.choose n h.choose_spec rfl

/-- A degree-four operation that commutes with the coboundary gives a map
from the ordinary cohomological shift of the extended complex. -/
def shiftedMap (hm : ∀ n, m n ≫ L.d (4 + n) (4 + (n + 1)) = K.d n (n + 1) ≫ m (n + 1)) :
    (K.extend E)⟦(-4 : ℤ)⟧ ⟶ L.extend E where
  f := component K L m
  comm' i j hij := by
    change i + 1 = j at hij
    have H (n : ℕ) :
      component K L m ((4 + n : ℕ) : ℤ) ≫ (L.extend E).d ((4 + n : ℕ) : ℤ) ((4 + (n + 1) : ℕ) : ℤ) =
        ((K.extend E)⟦(-4 : ℤ)⟧).d ((4 + n : ℕ) : ℤ) ((4 + (n + 1) : ℕ) : ℤ) ≫
          component K L m ((4 + (n + 1) : ℕ) : ℤ) := by
      let a := ((4 + n : ℕ) : ℤ)
      let b := ((4 + (n + 1) : ℕ) : ℤ)
      have h₁ : E.f n = a + (-4 : ℤ) := by change (n : ℤ) = _; dsimp [a]; omega
      have h₂ : E.f (n + 1) = b + (-4 : ℤ) := by change ((n + 1 : ℕ) : ℤ) = _; dsimp [b]; omega
      have hK : ((K.extend E)⟦(-4 : ℤ)⟧).d a b =
          (K.extendXIso E h₁).hom ≫ K.d n (n + 1) ≫ (K.extendXIso E h₂).inv := by
        rw [CochainComplex.shiftFunctor_obj_d', show (-4 : ℤ).negOnePow = 1 by decide, one_smul]
        exact K.extend_d_eq E h₁ h₂
      have hL : (L.extend E).d a b =
          (L.extendXIso E (rfl : E.f (4 + n) = a)).hom ≫
            L.d (4 + n) (4 + (n + 1)) ≫ (L.extendXIso E (rfl : E.f (4 + (n + 1)) = b)).inv :=
        L.extend_d_eq E (rfl : E.f (4 + n) = a) (rfl : E.f (4 + (n + 1)) = b)
      rw [component_at, component_at, hK, hL]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      simpa only [Category.assoc] using congrArg (fun f => (K.extendXIso E h₁).hom ≫
        f ≫ (L.extendXIso E (rfl : E.f (4 + (n + 1)) = b)).inv) (hm n)
    by_cases hi : 4 ≤ i
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = ((4 + n : ℕ) : ℤ) := ⟨(i - 4).toNat, by omega⟩
      have hj : j = ((4 + (n + 1) : ℕ) : ℤ) := by omega
      subst j
      exact H n
    · have hzero : IsZero (((K.extend E)⟦(-4 : ℤ)⟧).X i) := by
        change IsZero ((K.extend E).X (i + (-4 : ℤ)))
        apply K.isZero_extend_X E
        intro n
        change (n : ℤ) ≠ i + (-4 : ℤ)
        omega
      exact hzero.eq_of_src _ _

/-- In each actual degree the shifted map is the specified component
conjugated by the canonical extension identifications. -/
theorem shiftedMap_f
    (hm : ∀ n, m n ≫ L.d (4 + n) (4 + (n + 1)) = K.d n (n + 1) ≫ m (n + 1))
    (n : ℕ) :
    (shiftedMap K L m hm).f ((4 + n : ℕ) : ℤ) =
      (K.extendXIso E (i' := ((4 + n : ℕ) : ℤ) + (-4 : ℤ)) (i := n) (by
        change (n : ℤ) = ((4 + n : ℕ) : ℤ) + (-4 : ℤ)
        omega)).hom ≫
      m n ≫ (L.extendXIso E (rfl : E.f (4 + n) = ((4 + n : ℕ) : ℤ))).inv :=
  component_at K L m n

#print axioms shiftedMap
#print axioms shiftedMap_f

end

end MumfordUpstream.SurfaceCochainShift
