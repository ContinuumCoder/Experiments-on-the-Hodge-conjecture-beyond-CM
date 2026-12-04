import OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage

/-! A comparison from an exact resolution to an injective resolution is
unique up to homotopy after its map on the augmented objects is fixed. -/

namespace MumfordUpstream.ResolutionComparisonHomotopy

open CategoryTheory Limits
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage

noncomputable section

variable {C : Type*} [Category* C] [Abelian C] {A B : C}

private def zeroHomotopy {K : Data A} {J : InjectiveResolution B}
    (f : K.complex ⟶ J.cocomplex) (h : K.augmentation ≫ f.f 0 = 0) : Homotopy f 0 := by
  have ex₀ := ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk K.augmentation (K.complex.d 0 1) K.augmentation_d) K.isKernel
  let g₀ := ex₀.descToInjective (f.f 0) h
  have h₀ : K.complex.d 0 1 ≫ g₀ = f.f 0 := ex₀.comp_descToInjective _ _
  have h₁' : K.complex.d 0 1 ≫ (f.f 1 - g₀ ≫ J.cocomplex.d 0 1) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, h₀, f.comm, sub_self]
  let g₁ := (exact_next K 0).descToInjective _ h₁'
  have h₁ : K.complex.d 1 2 ≫ g₁ = f.f 1 - g₀ ≫ J.cocomplex.d 0 1 :=
    (exact_next K 0).comp_descToInjective _ _
  refine Homotopy.mkCoinductive _ g₀ ?_ g₁ ?_ (fun n ⟨g, g', w⟩ => ?_)
  · simpa using h₀.symm
  · simpa [h₁] using (sub_add_cancel (f.f 1) (g₀ ≫ J.cocomplex.d 0 1)).symm
  · have h' : K.complex.d (n + 1) (n + 2) ≫
        (f.f (n + 2) - g' ≫ J.cocomplex.d (n + 1) (n + 2)) = 0 := by
      rw [Preadditive.comp_sub, ← f.comm, w, Preadditive.add_comp, Category.assoc,
        Category.assoc, J.cocomplex.d_comp_d, comp_zero, zero_add, sub_self]
    let g'' := (exact_next K (n + 1)).descToInjective _ h'
    have hg : K.complex.d (n + 2) (n + 3) ≫ g'' =
        f.f (n + 2) - g' ≫ J.cocomplex.d (n + 1) (n + 2) :=
      (exact_next K (n + 1)).comp_descToInjective _ _
    exact ⟨g'', by simp [hg]⟩

/-- The source is any exact augmented resolution. Injectivity is required
only on the target. -/
def comparisonHomotopy {K : Data A} {J : InjectiveResolution B}
    (f g : K.complex ⟶ J.cocomplex)
    (h : K.augmentation ≫ f.f 0 = K.augmentation ≫ g.f 0) : Homotopy f g :=
  Homotopy.equivSubZero.invFun (zeroHomotopy (f - g) (by
    change K.augmentation ≫ (f.f 0 - g.f 0) = 0
    rw [Preadditive.comp_sub, h, sub_self]))

#print axioms comparisonHomotopy

end

end MumfordUpstream.ResolutionComparisonHomotopy
