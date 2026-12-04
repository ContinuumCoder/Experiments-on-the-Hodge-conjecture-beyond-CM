import OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage

/-! An augmented exact complex maps into any termwise injective
cochain complex, with uniqueness up to homotopy. -/

namespace MumfordUpstream.TermwiseInjectiveResolutionMaps

open CategoryTheory Limits HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage

noncomputable section

variable {C : Type*} [Category* C] [Abelian C] {A : C}
  (R : Data A) (L : CochainComplex C ℕ) (hL : ∀ n, Injective (L.X n))

private def augZero (a : A ⟶ L.X 0) : R.complex.X 0 ⟶ L.X 0 :=
  haveI := hL 0
  Injective.factorThru a R.augmentation

private theorem augZero_comm (a : A ⟶ L.X 0) :
    R.augmentation ≫ augZero R L hL a = a :=
  haveI := hL 0
  Injective.comp_factorThru _ _

private theorem augExact :
    (ShortComplex.mk R.augmentation (R.complex.d 0 1) R.augmentation_d).Exact :=
  ShortComplex.exact_of_f_is_kernel _ R.isKernel

private def augOne (a : A ⟶ L.X 0) (ha : a ≫ L.d 0 1 = 0) : R.complex.X 1 ⟶ L.X 1 := by
  letI := hL 1
  refine (augExact R).descToInjective (augZero R L hL a ≫ L.d 0 1) ?_
  rw [← Category.assoc,augZero_comm,ha]

private theorem augOne_comm (a : A ⟶ L.X 0) (ha : a ≫ L.d 0 1 = 0) :
    R.complex.d 0 1 ≫ augOne R L hL a ha = augZero R L hL a ≫ L.d 0 1 := by
  letI := hL 1
  exact (augExact R).comp_descToInjective _ _

private def augNext (n : ℕ) (g : R.complex.X n ⟶ L.X n)
    (g' : R.complex.X (n + 1) ⟶ L.X (n + 1))
    (w : R.complex.d n (n + 1) ≫ g' = g ≫ L.d n (n + 1)) :
    Σ' g'' : R.complex.X (n + 2) ⟶ L.X (n + 2),
      R.complex.d (n + 1) (n + 2) ≫ g'' = g' ≫ L.d (n + 1) (n + 2) := by
  letI := hL (n + 2)
  refine ⟨(exact_next R n).descToInjective (g' ≫ L.d (n + 1) (n + 2)) ?_,
    (exact_next R n).comp_descToInjective _ _⟩
  rw [← Category.assoc,w,Category.assoc,L.d_comp_d,comp_zero]

/-- Extend a degree-zero cocycle over an exact source by recursively
using the injectivity of the target cochain groups. -/
def extendAugmentation (a : A ⟶ L.X 0) (ha : a ≫ L.d 0 1 = 0) : R.complex ⟶ L :=
  CochainComplex.mkHom _ _ (augZero R L hL a) (augOne R L hL a ha) (augOne_comm R L hL a ha).symm
    (fun n ⟨g,g',w⟩ => ⟨(augNext R L hL n g g' w.symm).1,(augNext R L hL n g g' w.symm).2.symm⟩)

theorem extendAugmentation_comm (a : A ⟶ L.X 0) (ha : a ≫ L.d 0 1 = 0) :
    R.augmentation ≫ (extendAugmentation R L hL a ha).f 0 = a :=
  augZero_comm R L hL a

private def zeroHomotopy (f : R.complex ⟶ L) (h : R.augmentation ≫ f.f 0 = 0) :
    Homotopy f 0 := by
  letI (n : ℕ) : Injective (L.X n) := hL n
  let g₀ := (augExact R).descToInjective (f.f 0) h
  have h₀ : R.complex.d 0 1 ≫ g₀ = f.f 0 := (augExact R).comp_descToInjective _ _
  have h₁' : R.complex.d 0 1 ≫ (f.f 1 - g₀ ≫ L.d 0 1) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, h₀, f.comm, sub_self]
  let g₁ := (exact_next R 0).descToInjective _ h₁'
  have h₁ : R.complex.d 1 2 ≫ g₁ = f.f 1 - g₀ ≫ L.d 0 1 :=
    (exact_next R 0).comp_descToInjective _ _
  refine Homotopy.mkCoinductive _ g₀ ?_ g₁ ?_ (fun n ⟨g,g',w⟩ => ?_)
  · simpa using h₀.symm
  · simpa [h₁] using (sub_add_cancel (f.f 1) (g₀ ≫ L.d 0 1)).symm
  · have h' : R.complex.d (n+1) (n+2) ≫
        (f.f (n+2) - g' ≫ L.d (n+1) (n+2)) = 0 := by
      rw [Preadditive.comp_sub,← f.comm,w,Preadditive.add_comp,Category.assoc,
        Category.assoc,L.d_comp_d,comp_zero,zero_add,sub_self]
    let g'' := (exact_next R (n+1)).descToInjective _ h'
    have hg : R.complex.d (n+2) (n+3) ≫ g'' = f.f (n+2) - g' ≫ L.d (n+1) (n+2) :=
      (exact_next R (n+1)).comp_descToInjective _ _
    exact ⟨g'',by simp [hg]⟩

/-- Equality on the augmentation determines the map up to homotopy
even when the target has higher cohomology. -/
def comparisonHomotopy (f g : R.complex ⟶ L)
    (h : R.augmentation ≫ f.f 0 = R.augmentation ≫ g.f 0) : Homotopy f g :=
  Homotopy.equivSubZero.invFun (zeroHomotopy R L hL (f - g) (by
    change R.augmentation ≫ (f.f 0 - g.f 0) = 0
    rw [Preadditive.comp_sub,h,sub_self]))

#print axioms extendAugmentation_comm
#print axioms comparisonHomotopy

end
end MumfordUpstream.TermwiseInjectiveResolutionMaps
