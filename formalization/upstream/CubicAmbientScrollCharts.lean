import MumfordUpstream.CubicAlgebraicAmbient
import OAI.AlgebraicGeometry.Resolution.Blowups.ProjectiveClosedImmersion

/-! The concrete finite and reciprocal projective scroll coordinates
for the ambient bundle of the compact cubic. -/

namespace MumfordUpstream.CubicAmbientScroll

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicAmbient CubicProjectiveBaseTransition
open OAI.AlgebraicGeometry.Resolution.Blowups.ProjectiveClosedImmersion.Construction

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def scrollDegree (j : Fin 5) : ℕ := ![2,1,1,2,0] j

abbrev ScrollIndex := Σ j : Fin 5, Fin (scrollDegree j + 1)

private theorem scrollIndex_card : Fintype.card ScrollIndex = 11 := by decide

def scrollIndexEquiv : Fin 11 ≃ ScrollIndex := (Fintype.equivFinOfCardEq scrollIndex_card).symm

abbrev scrollGrading (R : Type) [CommRing R] := homogeneousSubmodule (Fin 11) R

def scrollExponent (b : Bool) (i : ScrollIndex) : ℕ :=
  if b then scrollDegree i.1 - i.2.val else i.2.val

private def sectionCoordinate (b : Bool) (k : Fin 11) : MvPolynomial (Fin 5) chartBase :=
  C (Polynomial.X ^ scrollExponent b (scrollIndexEquiv k)) * X (scrollIndexEquiv k).1

def scrollChartHom (b : Bool) : scrollGrading chartBase →+*ᵍ gradedCoordinates chartBase where
  toRingHom := (aeval (R := chartBase) (sectionCoordinate b)).toRingHom
  map_mem {n} {f} h := by
    change (aeval (sectionCoordinate b) f).IsHomogeneous n
    have hh : (aeval (sectionCoordinate b) f).IsHomogeneous (1 * n) :=
      IsHomogeneous.aeval (show f.IsHomogeneous n from h) (sectionCoordinate b)
      (fun k => by
        exact isHomogeneous_C_mul_X _ _)
    exact (Nat.one_mul n) ▸ hh

@[simp] theorem scrollChartHom_X (b : Bool) (k : Fin 11) :
    scrollChartHom b (X k) =
      C (Polynomial.X ^ scrollExponent b (scrollIndexEquiv k)) * X (scrollIndexEquiv k).1 :=
  aeval_X (sectionCoordinate b) k

@[simp] theorem scrollChartHom_C (b : Bool) (a : chartBase) :
    scrollChartHom b (C a) = C a := by
  change aeval (sectionCoordinate b) (C a) = _
  rw [aeval_C, algebraMap_eq]

private def unitCoordinate (b : Bool) (j : Fin 5) : ScrollIndex :=
  ⟨j, ⟨if b then scrollDegree j else 0, by cases b <;> simp⟩⟩

private theorem unitCoordinate_exponent (b : Bool) (j : Fin 5) :
    scrollExponent b (unitCoordinate b j) = 0 := by
  cases b <;> simp [scrollExponent, unitCoordinate]

theorem scrollChartHom_surjective (b : Bool) : Function.Surjective (scrollChartHom b) := by
  let lift : MvPolynomial (Fin 5) chartBase →ₐ[chartBase] MvPolynomial (Fin 11) chartBase :=
    aeval fun j => X (scrollIndexEquiv.symm (unitCoordinate b j))
  have h : (scrollChartHom b).toRingHom.comp lift.toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change scrollChartHom b (lift (C a)) = C a
      simp [lift]
    · intro j
      change scrollChartHom b (lift (X j)) = X j
      rw [show lift (X j) = X (scrollIndexEquiv.symm (unitCoordinate b j)) from aeval_X _ _,
        scrollChartHom_X, Equiv.apply_symm_apply, unitCoordinate_exponent]
      simp [unitCoordinate]
  intro f
  exact ⟨lift f, RingHom.congr_fun h f⟩

/-- The scroll coordinates on either affine base chart give a closed
immersion into projective ten-space over that chart. -/
def scrollChart (b : Bool) : affineBaseModel ⟶ Proj (scrollGrading chartBase) :=
  projClosedMap (scrollChartHom b) (scrollChartHom_surjective b)

instance (b : Bool) : IsClosedImmersion (scrollChart b) := by
  unfold scrollChart
  infer_instance

#print axioms scrollChartHom_surjective
#print axioms scrollChart

end
end MumfordUpstream.CubicAmbientScroll
