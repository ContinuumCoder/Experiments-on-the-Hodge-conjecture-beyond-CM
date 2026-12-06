import MumfordUpstream.CubicRelativeToricChartAlgebra

/-! The relative transverse-chart certificate specializes along arbitrary coefficient changes. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R S : Type} [CommRing R] [CommRing S]

/-- The pointed chart certificate supplies the actual nonzero derivative
that remains invertible at the specialized point. -/
theorem relativeEtaleBoundary_exists_transverseDerivative (e : R →+* ℂ) (y : Fin 5 → ℂ)
    (g : MvPolynomial (Fin 5) R) (h : RelativeEtaleBoundaryCoordinates e y g) :
    ∃ i, y i ≠ 0 ∧ eval y (pderiv i (g.map e)) ≠ 0 := by
  obtain ⟨i,hi,f,n,φ,η,hEt,hBase,hG,hAxis,hPoint⟩ := h
  let a := pderiv i g
  let P := MvPolynomial (Fin 5) R
  let B := Localization.Away a
  let D := Localization.Away f
  have hu : IsUnit (algebraMap P D a) := by
    rw [IsScalarTower.algebraMap_apply P B D]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B) a).map (algebraMap B D)
  have hη := hu.map η
  rw [hPoint] at hη
  refine ⟨i,hi,?_⟩
  rw [pderiv_map]
  intro hzero
  have hK : a ∈ RingHom.ker ((eval y).comp (MvPolynomial.map e)) := RingHom.mem_ker.mpr hzero
  exact hη.ne_zero (Ideal.algebraMap_residueField_eq_zero.mpr hK)

/-- Coefficient change preserves the pointed étale normal-coordinate certificate. -/
theorem relativeEtaleBoundaryCoordinates_map (f : R →+* S) (e : S →+* ℂ) (y : Fin 5 → ℂ)
    (g : MvPolynomial (Fin 5) R) (h : RelativeEtaleBoundaryCoordinates (e.comp f) y g) :
    RelativeEtaleBoundaryCoordinates e y (g.map f) := by
  obtain ⟨i,hi,hf⟩ := relativeEtaleBoundary_exists_transverseDerivative _ _ _ h
  refine relativeEtaleBoundaryCoordinates_of_specialized_transverse e y _ i hi ?_
  rwa [MvPolynomial.map_map]

#print axioms relativeEtaleBoundaryCoordinates_map

end
end MumfordUpstream.CubicAmbientTopology
