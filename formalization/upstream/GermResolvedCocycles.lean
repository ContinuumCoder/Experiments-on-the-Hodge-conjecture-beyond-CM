import OAI.AlgebraicGeometry.Comparison.Betti.Acyclic.ResolutionExtCalculation
import OAI.AlgebraicGeometry.Comparison.Betti.HomologyExtNaturality
import OAI.AlgebraicGeometry.Comparison.Betti.NonnegativeResolutionClasses
import OAI.AlgebraicGeometry.Comparison.Betti.AugmentationCoefficientNormalization
import OAI.AlgebraicGeometry.Comparison.Betti.NonnegativeCocycleNaturality

/-! Acyclic resolutions represent Ext classes by actual cocycles.
The correspondence respects a specified map of augmented resolutions. -/

namespace Mumford.GermResolvedCocycles

open OAI CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage
open OAI.AlgebraicGeometry.Comparison.Betti.CochainClasses.Homology
open OAI.AlgebraicGeometry.Comparison.Betti.AugmentationExtension.Complex
open OAI.AlgebraicGeometry.Comparison.Betti.ExtendedAcyclicCocycles.Ext

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {R : Type v} [CommRing R] [Linear R C]
  [HasDerivedCategory.{w} C] [HasExt.{w} C]
  {A Y Y' : C} (D : Data Y)

def cocycleExt (n : ℕ) (z : A ⟶ D.complex.X n) (hz : z ≫ D.complex.d n (n + 1) = 0) :
    Ext.{w} A Y n :=
  let I := injectiveResolution Y
  let f := toInjective D I
  I.extMk (z ≫ f.f n) (n + 1) rfl
    (by rw [Category.assoc, f.comm, ← Category.assoc, hz, zero_comp])

theorem cocycleExt_hom (n : ℕ) (z : A ⟶ D.complex.X n)
    (hz : z ≫ D.complex.d n (n + 1) = 0) :
    (cocycleExt D n z hz).hom =
      ResolutionCocycleClass.Ext.resolutionCocycleHom
        (extendAugmentation (cochainAugmentation D))
        (extendedCocycle A D.complex n z)
        (extendedCocycle_closed A D.complex n z hz) :=
  NonnegativeResolutionClasses.Ext.normalizedResolution_extMk_hom (cochainAugmentation D)
    (injectiveResolution Y) (toInjective D (injectiveResolution Y))
    (toInjective_normalization D (injectiveResolution Y)) n z hz

/-- Every Ext class has a representative in the actual acyclic resolution. -/
theorem exists_cocycleExt (R : Type v) [CommRing R] [Linear R C]
    (hExt : ∀ p q, Subsingleton (Ext.{w} A (D.complex.X p) (q + 1)))
    (n : ℕ) (a : Ext.{w} A Y n) :
    ∃ (z : A ⟶ D.complex.X n) (hz : z ≫ D.complex.d n (n + 1) = 0),
      cocycleExt D n z hz = a := by
  let H := ((linearCoyoneda R C).obj (op A)).mapHomologicalComplex (.up ℕ)
  let K := H.obj D.complex
  let I := injectiveResolution Y
  let f := toInjective D I
  let e := Acyclic.ResolutionExtCalculation.acyclicResolutionHomologyExtEquiv (R := R) A D hExt n
  obtain ⟨z,hz,hzclass⟩ := cochainClass_surjective K n (e.symm a)
  refine ⟨z,hz,?_⟩
  have he := congrArg e hzclass
  rw [LinearEquiv.apply_symm_apply] at he
  change InjectiveHomologyExt.homologyExtLinearEquiv (R := R) (X := A) I n
    (HomologicalComplex.homologyMap (H.map f) n (cochainClass K n z hz)) = a at he
  rw [cochainClass_naturality] at he
  erw [HomologyExtNaturality.homologyExtLinearEquiv_class] at he
  exact he

theorem cocycleExt_naturality (D' : Data Y') (u : Y ⟶ Y') (f : D.complex ⟶ D'.complex)
    (hu : D.augmentation ≫ f.f 0 = u ≫ D'.augmentation)
    (n : ℕ) (z : A ⟶ D.complex.X n) (hz : z ≫ D.complex.d n (n + 1) = 0) :
    cocycleExt D' n (z ≫ f.f n) (by rw [Category.assoc, f.comm, ← Category.assoc, hz, zero_comp]) =
      (cocycleExt D n z hz).comp (Ext.mk₀ u) (add_zero n) := by
  have hs : cochainAugmentation D ≫ f =
      (CochainComplex.single₀ C).map u ≫ cochainAugmentation D' := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f, cochainAugmentation,
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero, CochainComplex.single₀_map_f_zero]
    exact hu
  have h := NonnegativeResolutionClasses.Ext.extendAugmentation_postcomp (cochainAugmentation D) f
  rw [hs, AugmentationCoefficientNormalization.ComplexExtension.extendAugmentation_precomp] at h
  let g := HomologicalComplex.extendMap f (ComplexShape.embeddingUpIntGE 0)
  have hc := ResolutionCocycleNaturality.Ext.resolutionCocycleHom_postcomp
    (extendAugmentation (cochainAugmentation D)) (extendAugmentation (cochainAugmentation D'))
    g u h (extendedCocycle A D.complex n z)
    (extendedCocycle_closed A D.complex n z hz)
  apply Ext.homAddEquiv.injective
  change (cocycleExt D' n (z ≫ f.f n)
    (by rw [Category.assoc, f.comm, ← Category.assoc, hz, zero_comp])).hom =
    ((cocycleExt D n z hz).comp (Ext.mk₀ u) (add_zero n)).hom
  rw [← Ext.hom_comp_singleFunctor_map_shift, cocycleExt_hom, cocycleExt_hom]
  rw [← hc]
  apply NonnegativeResolutionClasses.Ext.resolutionCocycleHom_congr
  exact (NonnegativeCocycleNaturality.Ext.extendedCocycle_postcomp n z f).symm

#print axioms exists_cocycleExt
#print axioms cocycleExt_naturality

end
end Mumford.GermResolvedCocycles
