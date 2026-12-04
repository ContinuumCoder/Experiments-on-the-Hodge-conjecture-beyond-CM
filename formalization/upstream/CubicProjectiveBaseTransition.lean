import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import OAI.AlgebraicGeometry.SheafCohomology.Projective.MvPolynomialClosure
import OAI.AlgebraicGeometry.SheafCohomology.Projective.ToSpecZero

/-! # Graded algebra changes for the cubic's projective bundle -/

namespace MumfordUpstream.CubicProjectiveBaseTransition

open AlgebraicGeometry CategoryTheory HomogeneousIdeal MvPolynomial Graded
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

universe u
variable {R S : Type u} [CommRing R] [CommRing S]

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev gradedCoordinates (R : Type u) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 5) R

/-- A coefficient-ring map canonically maps the homogeneous coordinate rings. -/
def coefficientGraded (f : R →+* S) : gradedCoordinates R →+*ᵍ gradedCoordinates S where
  toRingHom := MvPolynomial.map f
  map_mem h := MvPolynomial.IsHomogeneous.map h f

@[simp] theorem coefficientGraded_X (f : R →+* S) (j : Fin 5) :
    coefficientGraded f (X j) = X j := MvPolynomial.map_X f j

@[simp] theorem coefficientGraded_C (f : R →+* S) (a : R) :
    coefficientGraded f (C a) = C (f a) := MvPolynomial.map_C f a

theorem coefficientGraded_irrelevant_le (f : R →+* S) :
    (gradedCoordinates S)₊ ≤ (gradedCoordinates R)₊.map (coefficientGraded f) := by
  apply toIdeal_le_toIdeal_iff.mp
  refine MvPolynomialClosure.MvPolynomial.irrelevant_toIdeal_le_span_range_X.trans ?_
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [← coefficientGraded_X f i]
  apply Ideal.mem_map_of_mem
  exact HomogeneousIdeal.mem_irrelevant_of_mem (gradedCoordinates R) (show (0 : ℕ) < 1 by decide)
    (MvPolynomial.isHomogeneous_X R i)

def coefficientProjectiveMap (f : R →+* S) : Proj (gradedCoordinates S) ⟶ Proj (gradedCoordinates R) :=
  Proj.map (coefficientGraded f) (coefficientGraded_irrelevant_le f)

abbrev projectiveStructure (R : Type u) [CommRing R] :
    Proj (gradedCoordinates R) ⟶ Spec (CommRingCat.of R) :=
  MvPolynomialClosure.MvPolynomial.homogeneousProjπ

theorem coefficientProjectiveMap_over (f : R →+* S) :
    coefficientProjectiveMap f ≫ projectiveStructure R =
      projectiveStructure S ≫ Spec.map (CommRingCat.ofHom f) := by
  unfold coefficientProjectiveMap projectiveStructure MvPolynomialClosure.MvPolynomial.homogeneousProjπ
  rw [← Category.assoc, ToSpecZero.map_comp_toSpecZero, Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  ext a : 1
  apply Subtype.ext
  exact coefficientGraded_C f a

private def coordinateScaleAlg (d : Fin 5 → Rˣ) : MvPolynomial (Fin 5) R →ₐ[R] MvPolynomial (Fin 5) R :=
  MvPolynomial.aeval (fun j => C (d j : R) * X j)

/-- Scaling the homogeneous coordinates by base units preserves the grading. -/
def coordinateScaleGraded (d : Fin 5 → Rˣ) : gradedCoordinates R →+*ᵍ gradedCoordinates R where
  toRingHom := (coordinateScaleAlg d).toRingHom
  map_mem {n} {p} h := by
    change (coordinateScaleAlg d p).IsHomogeneous n
    have hp : (coordinateScaleAlg d p).IsHomogeneous (1 * n) :=
      MvPolynomial.IsHomogeneous.aeval h (fun j => C (d j : R) * X j)
        (fun j => by simpa only [pow_one] using MvPolynomial.isHomogeneous_C_mul_X_pow (d j : R) j 1)
    exact (Nat.one_mul n) ▸ hp

@[simp] theorem coordinateScaleGraded_X (d : Fin 5 → Rˣ) (j : Fin 5) :
    coordinateScaleGraded d (X j) = C (d j : R) * X j := MvPolynomial.aeval_X _ _

@[simp] theorem coordinateScaleGraded_C (d : Fin 5 → Rˣ) (a : R) :
    coordinateScaleGraded d (C a) = C a := by
  change coordinateScaleAlg d (C a) = _
  simp [coordinateScaleAlg]

theorem coordinateScale_irrelevant_le (d : Fin 5 → Rˣ) :
    (gradedCoordinates R)₊ ≤ (gradedCoordinates R)₊.map (coordinateScaleGraded d) := by
  apply toIdeal_le_toIdeal_iff.mp
  refine MvPolynomialClosure.MvPolynomial.irrelevant_toIdeal_le_span_range_X.trans ?_
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let J : Ideal (MvPolynomial (Fin 5) R) := ((gradedCoordinates R)₊.map (coordinateScaleGraded d)).toIdeal
  change X i ∈ J
  have hm : coordinateScaleGraded d (X i) ∈ J := by
    apply Ideal.mem_map_of_mem
    exact HomogeneousIdeal.mem_irrelevant_of_mem (gradedCoordinates R) (show (0 : ℕ) < 1 by decide)
      (MvPolynomial.isHomogeneous_X R i)
  have h := Ideal.mul_mem_left J (C (↑(d i)⁻¹ : R)) hm
  simpa only [coordinateScaleGraded_X, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] using h

theorem coordinateScaleCompInv (d : Fin 5 → Rˣ) :
    (coordinateScaleGraded (fun j => (d j)⁻¹)).comp (coordinateScaleGraded d) = GradedRingHom.id _ := by
  have h : (coordinateScaleAlg (fun j => (d j)⁻¹)).comp (coordinateScaleAlg d) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, coordinateScaleAlg, aeval_X, map_mul, aeval_C, AlgHom.id_apply,
      MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  apply DFunLike.ext
  intro p
  exact DFunLike.congr_fun h p

private theorem map_eq_id_of_graded_eq (g : gradedCoordinates R →+*ᵍ gradedCoordinates R)
    (hg : (gradedCoordinates R)₊ ≤ (gradedCoordinates R)₊.map g) (h : g = GradedRingHom.id _) :
    Proj.map g hg = 𝟙 (Proj (gradedCoordinates R)) := by
  subst g
  exact Proj.map_id

/-- Inverting a base parameter via a coefficient-ring isomorphism gives
the corresponding isomorphism of the projective schemes. -/
def coefficientProjectiveIso (e : R ≃+* S) : Proj (gradedCoordinates S) ≅ Proj (gradedCoordinates R) where
  hom := coefficientProjectiveMap e.toRingHom
  inv := coefficientProjectiveMap e.symm.toRingHom
  hom_inv_id := by
    unfold coefficientProjectiveMap
    rw [← Proj.map_comp]
    apply map_eq_id_of_graded_eq
    apply DFunLike.ext
    intro p
    have he : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := RingHom.ext (fun _ => e.apply_symm_apply _)
    change MvPolynomial.map e.toRingHom (MvPolynomial.map e.symm.toRingHom p) = p
    rw [MvPolynomial.map_map, he, MvPolynomial.map_id]
  inv_hom_id := by
    unfold coefficientProjectiveMap
    rw [← Proj.map_comp]
    apply map_eq_id_of_graded_eq
    apply DFunLike.ext
    intro p
    have he : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := RingHom.ext (fun _ => e.symm_apply_apply _)
    change MvPolynomial.map e.symm.toRingHom (MvPolynomial.map e.toRingHom p) = p
    rw [MvPolynomial.map_map, he, MvPolynomial.map_id]

/-- The fibre transition of the projective bundle is an actual scheme
isomorphism over the punctured base. -/
def projectiveDiagonalIso (d : Fin 5 → Rˣ) : Proj (gradedCoordinates R) ≅ Proj (gradedCoordinates R) where
  hom := Proj.map (coordinateScaleGraded d) (coordinateScale_irrelevant_le d)
  inv := Proj.map (coordinateScaleGraded (fun j => (d j)⁻¹)) (coordinateScale_irrelevant_le _)
  hom_inv_id := by
    rw [← Proj.map_comp]
    apply map_eq_id_of_graded_eq
    simpa only [inv_inv] using coordinateScaleCompInv (fun j => (d j)⁻¹)
  inv_hom_id := by
    rw [← Proj.map_comp]
    exact map_eq_id_of_graded_eq _ _ (coordinateScaleCompInv d)

theorem projectiveDiagonalIso_over (d : Fin 5 → Rˣ) :
    (projectiveDiagonalIso d).hom ≫ projectiveStructure R = projectiveStructure R := by
  change Proj.map (coordinateScaleGraded d) _ ≫ projectiveStructure R = _
  unfold projectiveStructure MvPolynomialClosure.MvPolynomial.homogeneousProjπ
  rw [← Category.assoc, ToSpecZero.map_comp_toSpecZero, Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  ext a : 1
  apply Subtype.ext
  exact coordinateScaleGraded_C d a

#print axioms coefficientProjectiveMap
#print axioms coefficientProjectiveMap_over
#print axioms coefficientProjectiveIso
#print axioms projectiveDiagonalIso

end

end MumfordUpstream.CubicProjectiveBaseTransition
