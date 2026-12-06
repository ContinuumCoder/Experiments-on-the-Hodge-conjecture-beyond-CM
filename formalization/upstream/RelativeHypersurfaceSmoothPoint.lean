import Mumford.CubicNativeStrictSaturation
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! A single nonvanishing coordinate derivative gives relative smoothness over an arbitrary noetherian coefficient ring. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory MvPolynomial Algebra
open Mumford.Cubic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {A ι : Type} [CommRing A] [Finite ι]

private theorem hypersurfaceAwayPartial_standardSmooth (g : MvPolynomial ι A) (i : ι) :
    IsStandardSmooth A (Localization.Away (Ideal.Quotient.mk (Ideal.span {g}) (pderiv i g))) := by
  let I : Ideal (MvPolynomial ι A) := Ideal.span (Set.range fun _ : Unit => g)
  let Q := MvPolynomial ι A ⧸ I
  let d : Q := Ideal.Quotient.mk I (pderiv i g)
  have hI : Ideal.span ({g} : Set (MvPolynomial ι A)) = I :=
    congrArg Ideal.span (Set.range_const : Set.range (fun _ : Unit => g) = {g}).symm
  rw [hI]
  let T := Localization.Away d
  let P : PreSubmersivePresentation A Q ι Unit :=
    PreSubmersivePresentation.naive (v := fun _ : Unit => g) (fun _ => i) (fun _ _ _ => Subsingleton.elim _ _)
  let L := PreSubmersivePresentation.localizationAway T d
  have hP : P.jacobian = d := by
    rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,Matrix.det_unique]
    rw [PreSubmersivePresentation.jacobiMatrix_apply]
    rfl
  have hL : L.jacobian = algebraMap Q T d := PreSubmersivePresentation.localizationAway_jacobian (S := T) d
  refine (show SubmersivePresentation A T (Unit ⊕ ι) (Unit ⊕ Unit) from
    { toPreSubmersivePresentation := L.comp P
      jacobian_isUnit := ?_ }).isStandardSmooth
  rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def,hP,hL]
  exact (IsLocalization.Away.algebraMap_isUnit (S := T) d).mul (IsLocalization.Away.algebraMap_isUnit (S := T) d)

abbrev relativeHypersurfaceStructure (g : MvPolynomial ι A) : Spec (.of (hypersurfaceRing g)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (hypersurfaceRing g)))

omit [Finite ι] in
theorem relativeHypersurfaceInAmbient_over (g : MvPolynomial ι A) :
    hypersurfaceInAmbient g ≫ Spec.map (CommRingCat.ofHom (C : A →+* MvPolynomial ι A)) = relativeHypersurfaceStructure g := by
  rw [hypersurfaceInAmbient,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rfl

instance relativeHypersurfaceStructure_finitePresentation [IsNoetherianRing A] (g : MvPolynomial ι A) :
    LocallyOfFinitePresentation (relativeHypersurfaceStructure g) := by
  rw [relativeHypersurfaceStructure,LocallyOfFinitePresentation.SpecMap_iff]
  exact RingHom.finitePresentation_algebraMap.mpr
    ((Algebra.FinitePresentation.of_finiteType (R := A) (A := hypersurfaceRing g)).mp inferInstance)

/-- Relative smoothness on the actual principal hypersurface is read
at the point by the corresponding partial derivative. -/
theorem relativeHypersurface_mem_smoothLocus_of_partial [IsNoetherianRing A]
    (g : MvPolynomial ι A) (i : ι) (y : Spec (.of (hypersurfaceRing g)))
    (hy : Ideal.Quotient.mk (Ideal.span {g}) (pderiv i g) ∉ y.asIdeal) :
    y ∈ (relativeHypersurfaceStructure g).smoothLocus := by
  let Q := hypersurfaceRing g
  let X := Spec (.of Q)
  let d : Q := Ideal.Quotient.mk (Ideal.span {g}) (pderiv i g)
  let U : X.Opens := PrimeSpectrum.basicOpen d
  let B := Localization.Away d
  let s := relativeHypersurfaceStructure g
  let : IsStandardSmooth A B := hypersurfaceAwayPartial_standardSmooth g i
  let l : Spec (.of B) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap Q B))
  have hl : Smooth (l ≫ s) := by
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap Q B)) ≫ Spec.map (CommRingCat.ofHom (algebraMap A Q)))
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,← IsScalarTower.algebraMap_eq]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  let E := basicOpenIsoSpecAway (R := .of Q) d
  have hE : E.hom ≫ l = U.ι := basicOpenIsoSpecAway_hom_SpecMap (R := .of Q) d
  have hU : Smooth (U.ι ≫ s) := by
    rw [← hE,Category.assoc]
    infer_instance
  have hx : (⟨y,hy⟩ : U) ∈ (U.ι ≫ s).smoothLocus := by
    rw [Scheme.Hom.smoothLocus_eq_top]
    trivial
  rw [← Scheme.Hom.preimage_smoothLocus_eq U.ι s] at hx
  exact hx

#print axioms relativeHypersurface_mem_smoothLocus_of_partial

end
end MumfordUpstream
