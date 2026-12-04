import Mumford.CubicNativeStrictSaturation
import Mumford.DoubleSolidScheme
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! A nonzero partial derivative gives a smooth neighbourhood of the
specified point of the actual singleton-ideal affine hypersurface. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {ι : Type} [Finite ι] (g : MvPolynomial ι ℂ)

abbrev complexHypersurfaceStructure : Spec (.of (hypersurfaceRing g)) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (hypersurfaceRing g)))

theorem hypersurfaceInAmbient_structure :
    hypersurfaceInAmbient g ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial ι ℂ))) =
      complexHypersurfaceStructure g := by
  change Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial ι ℂ) (hypersurfaceRing g))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial ι ℂ))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

instance complexHypersurfaceStructure_finitePresentation :
    LocallyOfFinitePresentation (complexHypersurfaceStructure g) := by
  rw [complexHypersurfaceStructure, LocallyOfFinitePresentation.SpecMap_iff]
  change (algebraMap ℂ (hypersurfaceRing g)).FinitePresentation
  exact RingHom.finitePresentation_algebraMap.mpr
    ((Algebra.FinitePresentation.of_finiteType (R := ℂ) (A := hypersurfaceRing g)).mp inferInstance)

theorem mem_hypersurfaceSmoothLocus_of_partial (i : ι) (y : Spec (.of (hypersurfaceRing g)))
    (hy : Ideal.Quotient.mk (Ideal.span {g}) (pderiv i g) ∉ y.asIdeal) :
    y ∈ (complexHypersurfaceStructure g).smoothLocus := by
  let A := hypersurfaceRing g
  let X := Spec (.of A)
  let d : A := Ideal.Quotient.mk (Ideal.span {g}) (pderiv i g)
  let U : X.Opens := PrimeSpectrum.basicOpen d
  let B := Localization.Away d
  let s : X ⟶ Spec (.of ℂ) := complexHypersurfaceStructure g
  let : LocallyOfFinitePresentation s := complexHypersurfaceStructure_finitePresentation g
  have hSmooth : Algebra.IsStandardSmooth ℂ B := by
    change Algebra.IsStandardSmooth ℂ
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {g}) (pderiv i g)))
    rw [show ({g} : Set (MvPolynomial ι ℂ)) = Set.range (fun _ : Unit => g) from
      (Set.range_const : Set.range (fun _ : Unit => g) = {g}).symm]
    exact Mumford.DoubleSolid.hypersurfaceAwayPartial_standardSmooth g i
  let l : Spec (.of B) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hl : Smooth (l ≫ s) := by
    change Smooth
      (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  let Q := basicOpenIsoSpecAway (R := .of A) d
  have hQ : Q.hom ≫ l = U.ι := basicOpenIsoSpecAway_hom_SpecMap (R := .of A) d
  have hU : Smooth (U.ι ≫ s) := by
    rw [← hQ, Category.assoc]
    infer_instance
  have hx : (⟨y, hy⟩ : U) ∈ (U.ι ≫ s).smoothLocus := by
    rw [Scheme.Hom.smoothLocus_eq_top]
    trivial
  rw [← Scheme.Hom.preimage_smoothLocus_eq U.ι s] at hx
  exact hx

#print axioms mem_hypersurfaceSmoothLocus_of_partial
#print axioms hypersurfaceInAmbient_structure

end

end MumfordUpstream
