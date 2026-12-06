import MumfordUpstream.GermResolvedCocycles
import Mathlib.Algebra.Homology.TotalComplex
import OAI.AlgebraicTopology.DeRham.Comparison.DoubleComplexSigns
import OAI.AlgebraicGeometry.Comparison.Betti.ResolutionFromQuasiIso

/-! A primitive compatible on all double intersections is an actual
primitive in the closed-strata total de Rham complex. -/

namespace Mumford.ClosedCechTotalPrimitive

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage
open Mumford.GermResolvedCocycles

noncomputable section

universe u v w

variable {C : Type u} [Category.{v} C]

section

variable [Preadditive C] [HasCoproducts.{0} C]

private abbrev c := ComplexShape.up ℕ

/-- The first column has the positive vertical sign in the actual total
complex. A vertically exact and horizontally compatible cochain is a boundary. -/
theorem compatible_primitive_total (K : HomologicalComplex₂ C c c) {A : C}
    (n : ℕ) (b : A ⟶ (K.X 0).X n) (h : b ≫ (K.d 0 1).f n = 0) :
    (b ≫ K.ιTotal c 0 n n (by simp [c])) ≫ (K.total c).d n (n + 1) =
      (b ≫ (K.X 0).d n (n + 1)) ≫ K.ιTotal c 0 (n + 1) (n + 1) (by simp [c]) := by
  change (b ≫ K.ιTotal c 0 n n _) ≫ (K.D₁ c n (n + 1) + K.D₂ c n (n + 1)) = _
  rw [Category.assoc, Preadditive.comp_add, ι_D₁, ι_D₂,
    d₁_eq K c (by rfl : c.Rel 0 1) n (n + 1) (by change 1 + n = n + 1; omega),
    d₂_eq K c 0 (by rfl : c.Rel n (n + 1)) (n + 1) (by simp [c])]
  have h₁ : ComplexShape.ε₁ c c c (0,n) = 1 := rfl
  have h₂ : ComplexShape.ε₂ c c c (0,n) = 1 := rfl
  simp only [h₁,h₂,one_smul,Preadditive.comp_add]
  rw [← Category.assoc b ((K.d 0 1).f n), h, zero_comp, zero_add, Category.assoc]

end

section

variable [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
  {A Y : C} (D : Data Y)

/-- A primitive in the actual resolution kills the normalized Ext class. -/
theorem cocycleExt_eq_zero_of_boundary (n : ℕ) (b : A ⟶ D.complex.X n)
    (z : A ⟶ D.complex.X (n + 1))
    (hz : z ≫ D.complex.d (n + 1) (n + 2) = 0) (hb : z = b ≫ D.complex.d n (n + 1)) :
    cocycleExt D (n + 1) z hz = 0 := by
  let I := injectiveResolution Y
  let f := toInjective D I
  have hz' : (z ≫ f.f (n + 1)) ≫ I.cocomplex.d (n + 1) (n + 2) = 0 := by
    rw [Category.assoc, f.comm, ← Category.assoc, hz, zero_comp]
  change I.extMk (z ≫ f.f (n + 1)) (n + 2) rfl hz' = 0
  apply (I.extMk_eq_zero_iff (z ≫ f.f (n + 1)) (n + 2) rfl hz' n rfl).2
  refine ⟨b ≫ f.f n,?_⟩
  rw [Category.assoc, f.comm, ← Category.assoc, ← hb]

#print axioms compatible_primitive_total
#print axioms cocycleExt_eq_zero_of_boundary

end

section

variable [Abelian C] [EnoughInjectives C] [HasCoproducts.{0} C]
  [HasDerivedCategory.{w} C] [HasExt.{w} C]
  {A Y Z : C} (D : Data Y)

omit [HasCoproducts.{0} C] in
/-- A boundary in any augmented target resolution kills the induced
restriction class. The primitive can use all columns of a total complex. -/
theorem cocycleExt_comp_eq_zero_of_primitive {L : CochainComplex C ℕ}
    (α : (CochainComplex.single₀ C).obj Z ⟶ L) [QuasiIso α]
    (f : D.complex ⟶ L) (res : Y ⟶ Z)
    (hres : D.augmentation ≫ f.f 0 = res ≫ α.f 0)
    (n : ℕ) (z : A ⟶ D.complex.X (n + 1)) (hz : z ≫ D.complex.d (n + 1) (n + 2) = 0)
    (b : A ⟶ L.X n) (hb : z ≫ f.f (n + 1) = b ≫ L.d n (n + 1)) :
    (cocycleExt D (n + 1) z hz).comp (CategoryTheory.Abelian.Ext.mk₀ res) (add_zero _) = 0 := by
  let D' := OAI.AlgebraicGeometry.Comparison.Betti.ResolutionFromQuasiIso.ofQuasiIsoAugmentation α
  rw [← cocycleExt_naturality D D' res f hres (n + 1) z hz]
  exact cocycleExt_eq_zero_of_boundary D' n b _ _ hb

/-- If the literal class restriction has compatible primitives in the
single-stratum column, its Ext class vanishes in the specified total resolution. -/
theorem cocycleExt_comp_eq_zero_of_totalPrimitive
    (K : HomologicalComplex₂ C c c)
    (α : (CochainComplex.single₀ C).obj Z ⟶ K.total c) [QuasiIso α]
    (f : D.complex ⟶ K.total c) (res : Y ⟶ Z)
    (hres : D.augmentation ≫ f.f 0 = res ≫ α.f 0)
    (n : ℕ) (z : A ⟶ D.complex.X (n + 1)) (hz : z ≫ D.complex.d (n + 1) (n + 2) = 0)
    (b : A ⟶ (K.X 0).X n) (hδ : b ≫ (K.d 0 1).f n = 0)
    (hb : z ≫ f.f (n + 1) = (b ≫ (K.X 0).d n (n + 1)) ≫
      K.ιTotal c 0 (n + 1) (n + 1) (by simp [c])) :
    (cocycleExt D (n + 1) z hz).comp (CategoryTheory.Abelian.Ext.mk₀ res) (add_zero _) = 0 := by
  exact cocycleExt_comp_eq_zero_of_primitive D α f res hres n z hz (b ≫ K.ιTotal c 0 n n (by simp [c]))
    (hb.trans (compatible_primitive_total K n b hδ).symm)

#print axioms cocycleExt_comp_eq_zero_of_primitive
#print axioms cocycleExt_comp_eq_zero_of_totalPrimitive

end

end
end Mumford.ClosedCechTotalPrimitive
