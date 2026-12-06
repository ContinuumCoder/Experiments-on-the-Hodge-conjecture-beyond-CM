import Mumford.CubicNewtonBoundaryNumeratorLinear
import Mumford.CubicEtaleLogNumeratorLift
import MumfordUpstream.CubicWitnessNewtonBoundaryChart

/-! The intrinsic numerators on the common étale polynomial charts
are scalar extensions of the actual Newton coefficient modules. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev P := MvPolynomial (Fin 5) ℂ

attribute [local instance] newtonPolynomialCoefficientModule

/-- The affine chart comparison in degree four, linear over the actual changed ring. -/
def newtonBoundaryFourCoefficientEtaleEquiv (k : Fin 29) {S : CommRingCat}
    (v : CommRingCat.of P ⟶ S) (hv : Etale (Spec.map v)) :
    letI : Algebra P S := v.hom.toAlgebra
    letI : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
    S ⊗[P] faceFourCoefficientSections (maximalFace k) ≃ₗ[S]
      logNumeratorLattice (K := ℂ) 4 (v.hom (chartExceptionalEquation k)) := by
  letI : Algebra P S := v.hom.toAlgebra
  letI : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
  letI : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let h := newtonBoundaryNumerator_etaleBaseChange k v hv 4
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
    (fourCoefficientSectionLinearEquivBoundaryNumerator k)).trans h.equiv

/-- The affine chart comparison in degree five. -/
def newtonBoundaryTopCoefficientEtaleEquiv (k : Fin 29) {S : CommRingCat}
    (v : CommRingCat.of P ⟶ S) (hv : Etale (Spec.map v)) :
    letI : Algebra P S := v.hom.toAlgebra
    letI : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
    S ⊗[P] faceTopCoefficientSections (maximalFace k) ≃ₗ[S]
      logNumeratorLattice (K := ℂ) 5 (v.hom (chartExceptionalEquation k)) := by
  letI : Algebra P S := v.hom.toAlgebra
  letI : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
  letI : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let h := newtonBoundaryNumerator_etaleBaseChange k v hv 5
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
    (topCoefficientSectionLinearEquivBoundaryNumerator k)).trans h.equiv

theorem newtonBoundaryFourCoefficientEtaleEquiv_tmul (k : Fin 29) {S : CommRingCat}
    (v : CommRingCat.of P ⟶ S) (hv : Etale (Spec.map v)) (s : S)
    (x : faceFourCoefficientSections (maximalFace k)) :
    letI : Algebra P S := v.hom.toAlgebra
    letI : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
    letI : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    newtonBoundaryFourCoefficientEtaleEquiv k v hv (s ⊗ₜ[P] x) =
      s • logNumeratorRestriction (K := ℂ) (B := S) 4 (chartExceptionalEquation k)
        (fourCoefficientSectionLinearEquivBoundaryNumerator k x) := by
  let : Algebra P S := v.hom.toAlgebra
  let : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
  let : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change newtonBoundaryFourCoefficientEtaleEquiv k v hv (s ⊗ₜ[P] x) = _
  rw [newtonBoundaryFourCoefficientEtaleEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  exact (newtonBoundaryNumerator_etaleBaseChange k v hv 4).equiv_tmul s _

theorem newtonBoundaryTopCoefficientEtaleEquiv_tmul (k : Fin 29) {S : CommRingCat}
    (v : CommRingCat.of P ⟶ S) (hv : Etale (Spec.map v)) (s : S)
    (x : faceTopCoefficientSections (maximalFace k)) :
    letI : Algebra P S := v.hom.toAlgebra
    letI : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
    letI : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    newtonBoundaryTopCoefficientEtaleEquiv k v hv (s ⊗ₜ[P] x) =
      s • logNumeratorRestriction (K := ℂ) (B := S) 5 (chartExceptionalEquation k)
        (topCoefficientSectionLinearEquivBoundaryNumerator k x) := by
  let : Algebra P S := v.hom.toAlgebra
  let : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
  let : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change newtonBoundaryTopCoefficientEtaleEquiv k v hv (s ⊗ₜ[P] x) = _
  rw [newtonBoundaryTopCoefficientEtaleEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  exact (newtonBoundaryNumerator_etaleBaseChange k v hv 5).equiv_tmul s _

private theorem logNumeratorRestriction_smul_comp {S T : CommRingCat}
    [Algebra P S] [Algebra ℂ S] [Algebra P T] [Algebra ℂ T] [Algebra S T]
    [IsScalarTower ℂ P S] [IsScalarTower ℂ P T] [IsScalarTower ℂ S T]
    [IsScalarTower P S T] (q : ℕ) (t : P) (s : S)
    (x : logNumeratorLattice (K := ℂ) q t) :
    (logNumeratorRestriction (K := ℂ) (B := T) q (algebraMap P S t)
        (s • logNumeratorRestriction (K := ℂ) (B := S) q t x)).val =
      (algebraMap S T s • logNumeratorRestriction (K := ℂ) (B := T) q t x).val := by
  rw [map_smul, Submodule.coe_smul_of_tower, Submodule.coe_smul]
  change algebraMap S T s •
      coefficientExteriorMap ℂ S T q (coefficientExteriorMap ℂ P S q x.val) =
    algebraMap S T s • coefficientExteriorMap ℂ P T q x.val
  rw [coefficientExteriorMap_comp_apply]

/-- Successive étale coordinate refinements commute with the degree-four
comparison on the pulled-back zero-pole coefficient generators. -/
theorem newtonBoundaryFourCoefficientEtaleEquiv_restrict_tmul (k : Fin 29) {S T : CommRingCat}
    (v : CommRingCat.of P ⟶ S) (w : S ⟶ T) (hv : Etale (Spec.map v))
    (hvw : Etale (Spec.map (v ≫ w))) (s : S)
    (x : faceFourCoefficientSections (maximalFace k)) :
    letI : Algebra P S := v.hom.toAlgebra
    letI : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
    letI : Algebra P T := (v ≫ w).hom.toAlgebra
    letI : Algebra ℂ T := ((v ≫ w).hom.comp (algebraMap ℂ P)).toAlgebra
    letI : Algebra S T := w.hom.toAlgebra
    letI : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (logNumeratorRestriction (K := ℂ) (B := T) 4 (v.hom (chartExceptionalEquation k))
        (newtonBoundaryFourCoefficientEtaleEquiv k v hv (s ⊗ₜ[P] x))).val =
      (newtonBoundaryFourCoefficientEtaleEquiv k (v ≫ w) hvw (w.hom s ⊗ₜ[P] x)).val := by
  let : Algebra P S := v.hom.toAlgebra
  let : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
  let : Algebra P T := (v ≫ w).hom.toAlgebra
  let : Algebra ℂ T := ((v ≫ w).hom.comp (algebraMap ℂ P)).toAlgebra
  let : Algebra S T := w.hom.toAlgebra
  let : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower ℂ P T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower P S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change (logNumeratorRestriction (K := ℂ) (B := T) 4 (v.hom (chartExceptionalEquation k))
    (newtonBoundaryFourCoefficientEtaleEquiv k v hv (s ⊗ₜ[P] x))).val = _
  rw [newtonBoundaryFourCoefficientEtaleEquiv_tmul, newtonBoundaryFourCoefficientEtaleEquiv_tmul]
  exact logNumeratorRestriction_smul_comp 4 (chartExceptionalEquation k) s
    (fourCoefficientSectionLinearEquivBoundaryNumerator k x)

/-- The top zero-pole coefficient has the same compatibility with
restriction through a successive étale coordinate refinement. -/
theorem newtonBoundaryTopCoefficientEtaleEquiv_restrict_tmul (k : Fin 29) {S T : CommRingCat}
    (v : CommRingCat.of P ⟶ S) (w : S ⟶ T) (hv : Etale (Spec.map v))
    (hvw : Etale (Spec.map (v ≫ w))) (s : S)
    (x : faceTopCoefficientSections (maximalFace k)) :
    letI : Algebra P S := v.hom.toAlgebra
    letI : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
    letI : Algebra P T := (v ≫ w).hom.toAlgebra
    letI : Algebra ℂ T := ((v ≫ w).hom.comp (algebraMap ℂ P)).toAlgebra
    letI : Algebra S T := w.hom.toAlgebra
    letI : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (logNumeratorRestriction (K := ℂ) (B := T) 5 (v.hom (chartExceptionalEquation k))
        (newtonBoundaryTopCoefficientEtaleEquiv k v hv (s ⊗ₜ[P] x))).val =
      (newtonBoundaryTopCoefficientEtaleEquiv k (v ≫ w) hvw (w.hom s ⊗ₜ[P] x)).val := by
  let : Algebra P S := v.hom.toAlgebra
  let : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
  let : Algebra P T := (v ≫ w).hom.toAlgebra
  let : Algebra ℂ T := ((v ≫ w).hom.comp (algebraMap ℂ P)).toAlgebra
  let : Algebra S T := w.hom.toAlgebra
  let : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower ℂ P T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower P S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change (logNumeratorRestriction (K := ℂ) (B := T) 5 (v.hom (chartExceptionalEquation k))
    (newtonBoundaryTopCoefficientEtaleEquiv k v hv (s ⊗ₜ[P] x))).val = _
  rw [newtonBoundaryTopCoefficientEtaleEquiv_tmul, newtonBoundaryTopCoefficientEtaleEquiv_tmul]
  exact logNumeratorRestriction_smul_comp 5 (chartExceptionalEquation k) s
    (topCoefficientSectionLinearEquivBoundaryNumerator k x)

#print axioms newtonBoundaryTopCoefficientEtaleEquiv_restrict_tmul

#print axioms newtonBoundaryFourCoefficientEtaleEquiv
#print axioms newtonBoundaryTopCoefficientEtaleEquiv
#print axioms newtonBoundaryFourCoefficientEtaleEquiv_tmul
#print axioms newtonBoundaryTopCoefficientEtaleEquiv_tmul
#print axioms newtonBoundaryFourCoefficientEtaleEquiv_restrict_tmul

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
