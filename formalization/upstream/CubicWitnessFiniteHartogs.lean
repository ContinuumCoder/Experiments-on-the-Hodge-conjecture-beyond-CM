import MumfordUpstream.CubicWitnessProperModification
import MumfordUpstream.CubicWitnessSingularPoints
import MumfordUpstream.AffineSchemeHartogs
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Extension of regular coefficients across the two removed points in
the actual affine chart of the compact cubic ambient. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAmbientTopology
open scoped AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private abbrev P := MvPolynomial (Fin 2) ℂ
private abbrev R := MvPolynomial (Fin 3) P
private abbrev N := CommRingCat.of NewtonAmbientRing
private abbrev S := Spec N
private abbrev U := witnessFiniteAffineEmbedding ⁻¹ᵁ witnessModelOutside

private def coordinateIndex : Fin 3 ⊕ Fin 2 ≃ Fin 5 :=
  Equiv.ofBijective (Sum.elim (![0, 2, 3] : Fin 3 → Fin 5) (![1, 4] : Fin 2 → Fin 5)) (by decide)

private def coordinateRingEquiv : R ≃ₐ[ℂ] NewtonAmbientRing :=
  (sumAlgEquiv ℂ (Fin 3) (Fin 2)).symm.trans (renameEquiv ℂ coordinateIndex)

private def coordinateSections : R →+* Γ(S, ⊤) :=
  (Scheme.ΓSpecIso N).inv.hom.comp coordinateRingEquiv.toRingHom

private def coordinateAlgebraMap : P →+* Γ(S, ⊤) :=
  coordinateSections.comp (algebraMap P R)

private theorem coordinateSections_bijective : Function.Bijective coordinateSections :=
  (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso N).inv).comp coordinateRingEquiv.bijective

private theorem coordinateAlgebraMap_X (i : Fin 2) :
    coordinateAlgebraMap (X i) = (Scheme.ΓSpecIso N).inv (X (![1, 4] i)) := by
  change (Scheme.ΓSpecIso N).inv
    (renameEquiv ℂ coordinateIndex ((sumAlgEquiv ℂ (Fin 3) (Fin 2)).symm (C (X i)))) = _
  rw [sumAlgEquiv_symm_C_X, renameEquiv_apply, rename_X]
  rfl

private theorem coordinateVanishing (i j : Fin 2) :
    (X (![1, 4] i) : NewtonAmbientRing) ∈ (witnessFinitePoint j).asIdeal := by
  change eval (actualFramedCenter (witnessRows ℂ) 8 j) (X (![1, 4] i)) = 0
  rw [eval_X, witnessCenter_eq]
  fin_cases i <;> fin_cases j <;> simp [witnessPoint0Coordinates, witnessPoint1Coordinates]

private theorem coordinateOpen_off_centres (i : Fin 2) :
    S.basicOpen (coordinateAlgebraMap (X i)) ≤ U := by
  rw [coordinateAlgebraMap_X, basicOpen_eq_of_affine]
  intro p hp
  change witnessFiniteAffineEmbedding p ∉ witnessCompactPoints
  rintro ⟨j, hj⟩
  have hEq : witnessFinitePoint j = p :=
    witnessFiniteAffineEmbedding.isOpenEmbedding.injective hj
  exact hp (hEq ▸ coordinateVanishing i j)

/-- Every regular function on the affine witness chart with the two
centres removed extends uniquely on that same affine chart. -/
theorem witnessFiniteAffine_hartogs (s : Γ(S, U)) :
    ∃! t : Γ(S, ⊤), S.presheaf.map (homOfLE le_top : U ⟶ ⊤).op t = s := by
  let : Algebra P Γ(S, ⊤) := coordinateAlgebraMap.toAlgebra
  let : Module.Flat P Γ(S, ⊤) := by
    apply RingHom.flat_algebraMap_iff.mp
    change coordinateAlgebraMap.Flat
    exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat P R))
      (RingHom.Flat.of_bijective coordinateSections_bijective)
  exact AffineHartogs.affine_hartogs ℂ S U
    (coordinateOpen_off_centres 0) (coordinateOpen_off_centres 1) s

#print axioms witnessFiniteAffine_hartogs

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
