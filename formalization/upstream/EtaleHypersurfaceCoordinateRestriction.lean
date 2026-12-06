import OAI.AlgebraicGeometry.Resolution.Blowups.BoundaryModel.Intersections

/-! Restricting an étale coordinate map to a single coordinate hypersurface retains the other coordinates. -/

namespace MumfordUpstream

open OAI.AlgebraicGeometry.Resolution.Blowups
open Smooth.SubsetCenter.Construction
open Smooth.TransformedCoordinateHypersurface.Construction
open MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {R B σ : Type} [CommRing R] [CommRing B] [Algebra R B] [DecidableEq σ]

/-- Killing one chosen coordinate leaves an étale map with every remaining
coordinate read out by its original function. -/
theorem exists_etaleHypersurface_coordinateRestriction
    (φ : MvPolynomial σ R →+* B) (hEt : φ.Etale) (hR : ∀ r, φ (C r) = algebraMap R B r)
    (j : σ) (g : B) (hg : φ (X j) = g) :
    ∃ f : MvPolynomial {i : σ // i ∉ ({j} : Finset σ)} R →ₐ[R] B ⧸ Ideal.span {g},
      f.toRingHom.Etale ∧ ∀ i, f (X i) = Ideal.Quotient.mk _ (φ (X i.val)) := by
  let S := MvPolynomial σ R
  let J := SubsetCoordinateBlowup.Construction.subsetCoordinateIdeal (R := R) ({j} : Finset σ)
  let : Algebra S B := φ.toAlgebra
  let : Algebra.Etale S B := hEt.toAlgebra
  let : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq (fun a => (hR a).symm)
  have hJ : J.map (algebraMap S B) = Ideal.span {g} := by
    change Ideal.map φ (Ideal.span ((X : σ → S) '' (({j} : Finset σ) : Set σ))) = _
    rw [Finset.coe_singleton,Set.image_singleton,Ideal.map_span,Set.image_singleton,hg]
  let B₀ := B ⧸ J.map (algebraMap S B)
  let : IsScalarTower R (S ⧸ J) B₀ := extendedQuotient_scalarTower J
  let : Algebra.Etale (S ⧸ J) B₀ := Coordinate.Hypersurface.Construction.etale_quotient_of_etale J
  let u := IsScalarTower.toAlgHom R (S ⧸ J) B₀
  let v := (subsetCoordinateCenterAlgEquiv (R := R) ({j} : Finset σ)).symm
  let w := Ideal.quotientEquivAlgOfEq R hJ
  have hu : u.toRingHom.Etale := (RingHom.etale_algebraMap (R := S ⧸ J) (S := B₀)).mpr inferInstance
  have hv := RingHom.Etale.of_bijective v.bijective
  have hw := RingHom.Etale.of_bijective w.bijective
  refine ⟨w.toAlgHom.comp (u.comp v.toAlgHom),?_ ,?_⟩
  · exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _ hv hu) hw
  · intro i
    have hi : v (X i) = Ideal.Quotient.mk J (X i.val) := polynomialToSubsetCenter_X _ i
    change w (u (v (X i))) = _
    rw [hi]
    rfl

#print axioms exists_etaleHypersurface_coordinateRestriction

end
end MumfordUpstream
