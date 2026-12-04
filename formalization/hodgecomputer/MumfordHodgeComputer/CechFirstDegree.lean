import HodgeComputer.Constructions.CechDeRham.Bicomplex

/-! Degree-one representatives for the Čech bicomplex of a two-term complex. -/

namespace Mumford.HodgeComputerComparison

open HodgeComputer.CechDeRham

universe u v

variable {K : Type u} [CommRing K]

/-- The first row only needs exactness at Čech degree one. Every degree-one
total cocycle then has a representative in the Čech-degree-zero term of
the second row, closed for both differentials. -/
theorem firstDegree_lastTermRepresentative (B : KBicomplex.{u, v} K)
    (hExact : ∀ z : B.obj 1 0, B.dH 1 0 z = 0 →
      ∃ b : B.obj 0 0, B.dH 0 0 b = z)
    (x : B.totObj 1) (hx : B.totD 1 x = 0) :
    ∃ (a : B.obj 0 1) (b : B.totObj 0),
      B.dH 0 1 a = 0 ∧ B.dV 0 1 a = 0 ∧
        x - B.totD 0 b = B.totSingle (n := 1) (p₀ := 0) (q₀ := 1) rfl a := by
  have h10 : B.dH 1 0 (x 1 0 ⟨rfl⟩) = 0 := by
    have h := congrFun (congrFun (congrFun hx 2) 0) ⟨rfl⟩
    simpa only [B.totD_succ_zero, Pi.zero_apply] using h
  obtain ⟨b₀, hb₀⟩ := hExact _ h10
  let b := B.totSingle (n := 0) (p₀ := 0) (q₀ := 0) rfl b₀
  let y := x - B.totD 0 b
  have hdd : B.totD 1 (B.totD 0 b) = 0 := by
    simpa using LinearMap.congr_fun (B.totD_comp_totD 0) b
  have hy : B.totD 1 y = 0 := by
    simp only [y, map_sub, hx, hdd, sub_zero]
  have hy10 : y 1 0 ⟨rfl⟩ = 0 := by
    change x 1 0 ⟨rfl⟩ - B.totD 0 b 1 0 ⟨rfl⟩ = 0
    simp only [B.totD_succ_zero, b, B.totSingle_self, hb₀, sub_self]
  let a := y 0 1 ⟨rfl⟩
  have hh : B.dH 0 1 a = 0 := by
    have h := congrFun (congrFun (congrFun hy 1) 1) ⟨rfl⟩
    simpa only [B.totD_succ_succ, Pi.zero_apply, hy10, map_zero, smul_zero, add_zero] using h
  have hv : B.dV 0 1 a = 0 := by
    have h := congrFun (congrFun (congrFun hy 0) 2) ⟨rfl⟩
    simpa only [B.totD_zero_succ, Pi.zero_apply] using h
  refine ⟨a,b,hh,hv,?_⟩
  change y = _
  funext p q i
  have hi := i.down
  by_cases hp : p = 0
  · subst p
    have hq : q = 1 := by omega
    subst q
    exact (B.totSingle_self rfl a).symm
  · have hp' : p = 1 := by omega
    have hq : q = 0 := by omega
    subst p
    subst q
    rw [B.totSingle_ne_p _ _ _ hp]
    exact hy10

#print axioms firstDegree_lastTermRepresentative

end Mumford.HodgeComputerComparison
