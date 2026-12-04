import MumfordHodgeComputer.CechFirstDegree
import Mumford.CubicToricCoefficientH1

/-! The Newton cover computation supplies the exact row needed to eliminate
the degree-one Čech component of a double-pole cocycle. -/

namespace Mumford.HodgeComputerComparison

open HodgeComputer.CechDeRham Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates

theorem cubicToric_lastTermRepresentative (B : KBicomplex ℤ)
    (row : ∀ p, B.obj p 0 ≃+ ((k : Fin 5) → witnessCoefficientCechCochain k p))
    (row_comm : ∀ p (z : B.obj p 0) k, row (p + 1) (B.dH p 0 z) k =
      abelianCechDelta _ _ p (row p z k))
    (x : B.totObj 1) (hx : B.totD 1 x = 0) :
    ∃ (a : B.obj 0 1) (b : B.totObj 0),
      B.dH 0 1 a = 0 ∧ B.dV 0 1 a = 0 ∧
        x - B.totD 0 b = B.totSingle (n := 1) (p₀ := 0) (q₀ := 1) rfl a := by
  apply firstDegree_lastTermRepresentative B ?_ x hx
  intro z hz
  have hd (k : Fin 5) : abelianCechDelta _ _ 1 (row 1 z k) = 0 := by
    rw [← row_comm, hz, map_zero, Pi.zero_apply]
  choose lifts hlifts using fun k => witnessCoefficientCech_one_cocycle_is_boundary k _ (hd k)
  refine ⟨(row 0).symm lifts, (row 1).injective ?_⟩
  funext k
  rw [row_comm, AddEquiv.apply_symm_apply, hlifts]

#print axioms cubicToric_lastTermRepresentative

end Mumford.HodgeComputerComparison
