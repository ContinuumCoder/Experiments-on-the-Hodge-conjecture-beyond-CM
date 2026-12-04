import Mumford.CubicQuarticReduction
import Mumford.CubicResultants

/-!
# Newton edge and triangle tests in characteristic zero

The residue-field certificates determine which values a critical point can
have. The actual Sylvester resultants therefore pass the same nonvanishing
and coprimality tests. Their degrees are preserved under specialization.
This gives the characteristic-zero tests for the quartics of the two
printed local charts.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

section ResidueTests

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [IsAlgClosed L]

private theorem criticalValueResultant_aeval_eq_zero_iff
    {f : F[X]} (hf : f.natDegree ≤ 4) (hd : f.derivative.natDegree = 3) (v : L) :
    aeval v (criticalValueResultant f) = 0 ↔
      ∃ u : L, (f.derivative.map (algebraMap F L)).eval u = 0 ∧
        (f.map (algebraMap F L)).eval u = v := by
  rw [← eval_map_algebraMap, criticalValueResultant_map]
  have hm : (f.map (algebraMap F L)).derivative.natDegree = 3 := by
    rwa [derivative_map, natDegree_map_eq_of_injective (algebraMap F L).injective]
  simpa only [derivative_map] using
    criticalValueResultant_eval_eq_zero_iff (natDegree_map_le.trans hf) hm
      (IsAlgClosed.splits _) v

theorem criticalValueResultant_eval_ne_zero_of_certificate
    {f r : F[X]} {δ : F} (hf : f.natDegree ≤ 4) (hd : f.derivative.natDegree = 3)
    (hcrit : f.derivative ∣ r.comp f) (hδ : r.eval (-δ) ≠ 0) :
    (criticalValueResultant f).eval (-δ) ≠ 0 := by
  intro hz
  let i : F →+* AlgebraicClosure F := algebraMap F _
  have he : aeval (i (-δ)) (criticalValueResultant f) = 0 := by
    rw [← eval_map_algebraMap]
    change ((criticalValueResultant f).map i).eval (i (-δ)) = 0
    rw [eval_map_apply, hz, map_zero]
  obtain ⟨u, hu, hv⟩ := (criticalValueResultant_aeval_eq_zero_iff hf hd (i (-δ))).mp he
  exact no_edge_critical_zero i hcrit hδ hu (by rw [hv, map_neg, add_neg_cancel])

theorem criticalValueResultant_isCoprime_of_certificates
    {f g r s : F[X]} {δ : F}
    (hf : f.natDegree ≤ 4) (hg : g.natDegree ≤ 4)
    (hdf : f.derivative.natDegree = 3) (hdg : g.derivative.natDegree = 3)
    (hcrit : f.derivative ∣ r.comp f) (hcrit' : g.derivative ∣ s.comp g)
    (hcop : IsCoprime r (s.comp (reflectValue δ))) :
    IsCoprime (criticalValueResultant f)
      ((criticalValueResultant g).comp (reflectValue δ)) := by
  let E := AlgebraicClosure F
  let i : F →+* E := algebraMap F _
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F E _ _).mpr
  intro w
  by_contra! h
  obtain ⟨u, hu, huv⟩ := (criticalValueResultant_aeval_eq_zero_iff hf hdf w).mp h.1
  have hw : aeval (-i δ - w) (criticalValueResultant g) = 0 := by
    simpa [aeval_comp, reflectValue, i] using h.2
  obtain ⟨v, hv, hvw⟩ := (criticalValueResultant_aeval_eq_zero_iff hg hdg (-i δ - w)).mp hw
  exact no_triangle_critical_zero i hcrit hcrit' hcop hu hv (by rw [huv, hvw]; ring)

end ResidueTests

def valueMod19 : NewtonAxis → (ZMod 19)[X]
  | .p => value0p
  | .q => value0q
  | .r => value0r

def valueMod13 : NewtonAxis → (ZMod 13)[X]
  | .p => value1p
  | .q => value1q
  | .r => value1r

private theorem criticalMod19 (a : NewtonAxis) :
    (edgeMod19 a).derivative ∣ (valueMod19 a).comp (edgeMod19 a) := by
  cases a
  · exact phi0p_critical_values
  · exact phi0q_critical_values
  · exact phi0r_critical_values

private theorem criticalMod13 (a : NewtonAxis) :
    (edgeMod13 a).derivative ∣ (valueMod13 a).comp (edgeMod13 a) := by
  cases a
  · exact phi1p_critical_values
  · exact phi1q_critical_values
  · exact phi1r_critical_values

private theorem valueMod19_ne_zero (a : NewtonAxis) : (valueMod19 a).eval (-17) ≠ 0 := by
  cases a
  · rw [valueMod19, value0p_at_neg_delta]; decide
  · rw [valueMod19, value0q_at_neg_delta]; decide
  · rw [valueMod19, value0r_at_neg_delta]; decide

private theorem valueMod13_ne_zero (a : NewtonAxis) : (valueMod13 a).eval (-6) ≠ 0 := by
  cases a
  · rw [valueMod13, value1p_at_neg_delta]; decide
  · rw [valueMod13, value1q_at_neg_delta]; decide
  · rw [valueMod13, value1r_at_neg_delta]; decide

/-- The three unordered pairs of axes in the triangle tests. -/
inductive NewtonAxisPair where
  | pq
  | pr
  | qr

namespace NewtonAxisPair

def first : NewtonAxisPair → NewtonAxis
  | pq | pr => .p
  | qr => .q

def second : NewtonAxisPair → NewtonAxis
  | pq => .q
  | pr | qr => .r

end NewtonAxisPair

private theorem valueMod19_coprime (a : NewtonAxisPair) :
    IsCoprime (valueMod19 a.first) ((valueMod19 a.second).comp (reflectValue 17)) := by
  cases a
  · simpa [NewtonAxisPair.first, NewtonAxisPair.second, valueMod19, reflectValue, C_ofNat]
      using values0pq_coprime
  · simpa [NewtonAxisPair.first, NewtonAxisPair.second, valueMod19, reflectValue, C_ofNat]
      using values0pr_coprime
  · simpa [NewtonAxisPair.first, NewtonAxisPair.second, valueMod19, reflectValue, C_ofNat]
      using values0qr_coprime

private theorem valueMod13_coprime (a : NewtonAxisPair) :
    IsCoprime (valueMod13 a.first) ((valueMod13 a.second).comp (reflectValue 6)) := by
  cases a
  · simpa [NewtonAxisPair.first, NewtonAxisPair.second, valueMod13, reflectValue, C_ofNat]
      using values1pq_coprime
  · simpa [NewtonAxisPair.first, NewtonAxisPair.second, valueMod13, reflectValue, C_ofNat]
      using values1pr_coprime
  · simpa [NewtonAxisPair.first, NewtonAxisPair.second, valueMod13, reflectValue, C_ofNat]
      using values1qr_coprime

theorem edgeMod19_derivative_natDegree (a : NewtonAxis) : (edgeMod19 a).derivative.natDegree = 3 :=
  derivative_natDegree_of_quartic (edgeMod19_natDegree a) (by decide)

theorem edgeMod13_derivative_natDegree (a : NewtonAxis) : (edgeMod13 a).derivative.natDegree = 3 :=
  derivative_natDegree_of_quartic (edgeMod13_natDegree a) (by decide)

theorem criticalValueResultant_mod19_nonzero (a : NewtonAxis) :
    (criticalValueResultant (edgeMod19 a)).eval (-17) ≠ 0 :=
  criticalValueResultant_eval_ne_zero_of_certificate (edgeMod19_natDegree a).le
    (edgeMod19_derivative_natDegree a) (criticalMod19 a) (valueMod19_ne_zero a)

theorem criticalValueResultant_mod13_nonzero (a : NewtonAxis) :
    (criticalValueResultant (edgeMod13 a)).eval (-6) ≠ 0 :=
  criticalValueResultant_eval_ne_zero_of_certificate (edgeMod13_natDegree a).le
    (edgeMod13_derivative_natDegree a) (criticalMod13 a) (valueMod13_ne_zero a)

theorem criticalValueResultant_mod19_coprime (a : NewtonAxisPair) :
    IsCoprime (criticalValueResultant (edgeMod19 a.first))
      ((criticalValueResultant (edgeMod19 a.second)).comp (reflectValue 17)) :=
  criticalValueResultant_isCoprime_of_certificates (edgeMod19_natDegree a.first).le
    (edgeMod19_natDegree a.second).le (edgeMod19_derivative_natDegree a.first)
    (edgeMod19_derivative_natDegree a.second) (criticalMod19 a.first) (criticalMod19 a.second)
    (valueMod19_coprime a)

theorem criticalValueResultant_mod13_coprime (a : NewtonAxisPair) :
    IsCoprime (criticalValueResultant (edgeMod13 a.first))
      ((criticalValueResultant (edgeMod13 a.second)).comp (reflectValue 6)) :=
  criticalValueResultant_isCoprime_of_certificates (edgeMod13_natDegree a.first).le
    (edgeMod13_natDegree a.second).le (edgeMod13_derivative_natDegree a.first)
    (edgeMod13_derivative_natDegree a.second) (criticalMod13 a.first) (criticalMod13 a.second)
    (valueMod13_coprime a)

section CharacteristicZero

open NewtonCoefficientRing

variable {K : Type*} [Field K] [CharZero K]

/-- Every Newton edge with variables `w,t` is nondegenerate at `o₀` after setting `t=1`. -/
theorem edge0_no_critical_zero (a : NewtonAxis) {u : K}
    (hu : (edge0 K a).derivative.eval u = 0) : delta0 K + (edge0 K a).eval u ≠ 0 := by
  have h := no_edge_critical_zero_of_resultant_specialization
    (toCharZero K) (toCharZero_injective K) reduce19
    (f := localizedEdge0 a) (δ := localizedDelta0)
    (by simp [edge0_natDegree])
    (by simpa using criticalValueResultant_mod19_nonzero a)
    (u := u) (by simpa using hu)
  simpa using h

/-- Every Newton edge with variables `w,t` is nondegenerate at `o₁` after setting `t=1`. -/
theorem edge1_no_critical_zero (a : NewtonAxis) {u : K}
    (hu : (edge1 K a).derivative.eval u = 0) : delta1 K + (edge1 K a).eval u ≠ 0 := by
  have h := no_edge_critical_zero_of_resultant_specialization
    (toCharZero K) (toCharZero_injective K) reduce13
    (f := localizedEdge1 a) (δ := localizedDelta1)
    (by simp [edge1_natDegree])
    (by simpa using criticalValueResultant_mod13_nonzero a)
    (u := u) (by simpa using hu)
  simpa using h

/-- Every Newton triangle with variables `w,w',t` passes the critical-zero test at `o₀`. -/
theorem triangle0_no_critical_zero (a : NewtonAxisPair) {u v : K}
    (hu : (edge0 K a.first).derivative.eval u = 0)
    (hv : (edge0 K a.second).derivative.eval v = 0) :
    delta0 K + (edge0 K a.first).eval u + (edge0 K a.second).eval v ≠ 0 := by
  have h := no_triangle_critical_zero_of_resultant_specialization
    (toCharZero K) (toCharZero_injective K) reduce19
    (f := localizedEdge0 a.first) (g := localizedEdge0 a.second) (δ := localizedDelta0)
    (by simp [edge0_natDegree]) (by simp [edge0_natDegree])
    (by simp [natDegree_derivative, edge0_natDegree])
    (by simp [natDegree_derivative, edge0_natDegree])
    (by simp [edgeMod19_natDegree]) (by simp [edgeMod19_natDegree])
    (by simp [edgeMod19_derivative_natDegree]) (by simp [edgeMod19_derivative_natDegree])
    (by simpa using criticalValueResultant_mod19_coprime a)
    (u := u) (v := v) (by simpa using hu) (by simpa using hv)
  simpa using h

/-- Every Newton triangle with variables `w,w',t` passes the critical-zero test at `o₁`. -/
theorem triangle1_no_critical_zero (a : NewtonAxisPair) {u v : K}
    (hu : (edge1 K a.first).derivative.eval u = 0)
    (hv : (edge1 K a.second).derivative.eval v = 0) :
    delta1 K + (edge1 K a.first).eval u + (edge1 K a.second).eval v ≠ 0 := by
  have h := no_triangle_critical_zero_of_resultant_specialization
    (toCharZero K) (toCharZero_injective K) reduce13
    (f := localizedEdge1 a.first) (g := localizedEdge1 a.second) (δ := localizedDelta1)
    (by simp [edge1_natDegree]) (by simp [edge1_natDegree])
    (by simp [natDegree_derivative, edge1_natDegree])
    (by simp [natDegree_derivative, edge1_natDegree])
    (by simp [edgeMod13_natDegree]) (by simp [edgeMod13_natDegree])
    (by simp [edgeMod13_derivative_natDegree]) (by simp [edgeMod13_derivative_natDegree])
    (by simpa using criticalValueResultant_mod13_coprime a)
    (u := u) (v := v) (by simpa using hu) (by simpa using hv)
  simpa using h

end CharacteristicZero

end

end Mumford.Cubic
