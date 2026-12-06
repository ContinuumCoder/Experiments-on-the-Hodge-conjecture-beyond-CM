import MumfordUpstream.CubicReferenceJacobianFive

/-! # The local Jacobian ideal and the analytic critical locus -/

namespace MumfordUpstream.CubicAnalyticJets

open Filter MvPolynomial
open scoped Topology

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

private def restrictGerm {X : Type*} {L K : Filter X} (h : L ≤ K) :
    Germ K ℂ →+* Germ L ℂ where
  toFun g := g.compTendsto id (tendsto_id.mono_right h)
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := Germ.inductionOn₂ a b (fun _ _ => rfl)
  map_mul' a b := Germ.inductionOn₂ a b (fun _ _ => rfl)

private def restrictOriginGerm {n : ℕ} (S : Set (Coordinates n)) :
    OriginGerm n →+* Germ (𝓝[S] (0 : Coordinates n)) ℂ where
  toFun a := restrictGerm nhdsWithin_le_nhds a.val
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := (restrictGerm nhdsWithin_le_nhds).map_add a.val b.val
  map_mul' a b := (restrictGerm nhdsWithin_le_nhds).map_mul a.val b.val

private theorem restrictOriginGerm_polynomial {n : ℕ} (S : Set (Coordinates n))
    (p : MvPolynomial (Fin n) ℂ) :
    restrictOriginGerm S (polynomialGerm n p) =
      ((fun x : Coordinates n => eval x p) : Germ (𝓝[S] (0 : Coordinates n)) ℂ) := by
  change restrictGerm nhdsWithin_le_nhds (polynomialGerm n p).val = _
  rw [polynomialGerm_germ]
  rfl

/-- An analytic ideal membership certificate gives a neighborhood of the
origin in which every critical point of the actual polynomial is the
origin. Each coordinate may have its own nilpotence exponent. -/
theorem eventually_only_origin_critical_of_jacobian_powers {n : ℕ}
    (p : MvPolynomial (Fin n) ℂ) (exponent : Fin n → ℕ)
    (h : ∀ i, coordinate n i ^ exponent i ∈
      Ideal.span (Set.range (fun j : Fin n => derivativeGerm j (polynomialGerm n p)))) :
    ∀ᶠ x in 𝓝 (0 : Coordinates n), (∀ j : Fin n, eval x (pderiv j p) = 0) → x = 0 := by
  let S : Set (Coordinates n) := {x | ∀ j : Fin n, eval x (pderiv j p) = 0}
  let r := restrictOriginGerm S
  have hi : Ideal.span (Set.range (fun j : Fin n => derivativeGerm j (polynomialGerm n p))) ≤ RingHom.ker r := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change restrictOriginGerm S (derivativeGerm j (polynomialGerm n p)) = 0
    rw [derivativeGerm_polynomial, restrictOriginGerm_polynomial]
    apply Germ.coe_eq.mpr
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hx j
  have hc (i : Fin n) : ∀ᶠ x in 𝓝[S] (0 : Coordinates n), x i = 0 := by
    have hz : r (coordinate n i ^ exponent i) = 0 := hi (h i)
    rw [map_pow] at hz
    change (((fun x : Coordinates n => x i ^ exponent i) : Germ (𝓝[S] (0 : Coordinates n)) ℂ)) =
      ((fun _ : Coordinates n => (0 : ℂ)) : Germ (𝓝[S] (0 : Coordinates n)) ℂ) at hz
    exact (Germ.coe_eq.mp hz).mono (fun x hx => eq_zero_of_pow_eq_zero hx)
  have hS : ∀ᶠ x in 𝓝[S] (0 : Coordinates n), x = 0 :=
    (eventually_all.mpr hc).mono (fun x hx => funext hx)
  exact eventually_nhdsWithin_iff.mp hS

private theorem fullReference_coordinate_fifth_mem (i : Fin 5) :
    coordinate 5 i ^ 5 ∈ fullReferenceJacobianIdeal := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change fullQuotientMap (coordinate 5 i ^ 5) = 0
  rw [map_pow]
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  · rw [fullReferenceQuotient_Z_zero, zero_pow (by decide : 5 ≠ 0)]
  · exact pow_eq_zero_of_le (by decide : 3 ≤ 5) fullReferenceQuotient_T_cube
  · rw [← includeReferenceJacobian_coordinate, ← map_pow, cornerCoordinate_fifth_power, map_zero]

/-- The actual five-variable reference polynomial has an isolated
critical point at the origin. -/
theorem fullReference_isolated_critical_origin :
    ∀ᶠ x in 𝓝 (0 : Coordinates 5), (∀ j : Fin 5, eval x (pderiv j fullReferencePolynomial) = 0) ↔ x = 0 := by
  have hp (i : Fin 5) : eval (0 : Coordinates 5) (pderiv i fullReferencePolynomial) = 0 := by
    fin_cases i <;>
      norm_num [fullReferencePolynomial, cornerPolynomial, pderiv_pow, referenceCornerIndex, referenceT, referenceZ,
        smul_eq_mul]
  filter_upwards [eventually_only_origin_critical_of_jacobian_powers fullReferencePolynomial
    (fun _ => 5) fullReference_coordinate_fifth_mem] with x hx
  exact ⟨hx, fun h => h.symm ▸ hp⟩

#print axioms eventually_only_origin_critical_of_jacobian_powers
#print axioms fullReference_isolated_critical_origin

end

end MumfordUpstream.CubicAnalyticJets
