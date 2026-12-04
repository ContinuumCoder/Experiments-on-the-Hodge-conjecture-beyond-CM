import Mumford.CubicIncidenceCoordinates
import Mumford.CubicJacobianClassification

/-!
# Exclusion of singularities on the finite incidence open

For (e=1) and (x\ne 0,1), the inverse incidence substitution lifts
every first-order direction of the pencil to a direction of the cubic
chart. Thus the vanishing Jacobian of the cubic equation would force
all first-order evaluations of the pencil to vanish, contradicting
the incidence-plane calculation.
-/

namespace Mumford.Cubic

open MvPolynomial TrivSqZeroExt

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem dual_scaledEquation_zero (h b f s : K)
    (hs : FiniteJacobianVanishing ![h, 1, b, f, s, 0]) (v : Fin 6 → DualNumber K)
    (hbase : (fun j => (v j).fst) = ![h, 1, b, f, s, 0]) :
    scaledCubicEquation (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) = 0 := by
  let θ : MvPolynomial (Fin 6) K := scaledCubicEquation (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)
  have hf : eval (fun j => (v j).fst) θ = 0 := by
    rw [hbase]
    simpa [θ, scaledCubicEquation, map_ofNat] using hs.1
  have hd (j : Fin 6) : eval (fun i => (v i).fst) (pderiv j θ) = 0 := by
    rw [hbase]
    exact hs.2 j
  have he := eval₂_eq_zero_of_partials θ v hf hd
  change eval₂Hom (inlHom K K) v θ = 0 at he
  simpa only [θ, scaledCubicEquation, map_ofNat, map_mul, map_sub, map_add, map_neg, map_pow,
    eval₂Hom_X'] using he

private theorem incidencePencil_all_lifts_zero (h b f s : K)
    (hs : s ≠ 0) (hs1 : s ≠ 1)
    (hjac : FiniteJacobianVanishing ![h, 1, b, f, s, 0])
    (ds : K) (dy : Fin 4 → K) :
    incidencePencilEquation (dualLift s ds)
      (fun i => dualLift (incidenceCoordinates s ![h, b, 1, f] i) (dy i)) = 0 := by
  let s' := dualLift s ds
  let y : Fin 4 → K := incidenceCoordinates s ![h, b, 1, f]
  let y' := fun i => dualLift (y i) (dy i)
  let c := inverseIncidenceCoordinates s' (30 : DualNumber K)⁻¹ (5 : DualNumber K)⁻¹
    s'⁻¹ (s' - 1)⁻¹ y'
  have h30 : (30 : DualNumber K) = inl (30 : K) := (map_ofNat (inlHom K K) 30).symm
  have h5 : (5 : DualNumber K) = inl (5 : K) := (map_ofNat (inlHom K K) 5).symm
  have h30unit : (30 : DualNumber K) * (30 : DualNumber K)⁻¹ = 1 := by
    apply TrivSqZeroExt.mul_inv_cancel
    rw [h30, fst_inl]
    norm_num
  have h5unit : (5 : DualNumber K) * (5 : DualNumber K)⁻¹ = 1 := by
    apply TrivSqZeroExt.mul_inv_cancel
    rw [h5, fst_inl]
    norm_num
  have hsunit : s' * s'⁻¹ = 1 := TrivSqZeroExt.mul_inv_cancel (by simpa [s'] using hs)
  have hs1unit : (s' - 1) * (s' - 1)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by simpa [s'] using sub_ne_zero.mpr hs1)
  have hi : incidenceCoordinates s' c = y' :=
    incidenceCoordinates_inverse _ _ _ _ _ _ h30unit h5unit hsunit hs1unit
  have hc : (fun i => (c i).fst) = ![h, b, 1, f] := by
    have hm := inverseIncidenceCoordinates_map (fstHom K K K).toRingHom s'
      (30 : DualNumber K)⁻¹ (5 : DualNumber K)⁻¹ s'⁻¹ (s' - 1)⁻¹ y'
    have hmap : (fstHom K K K).toRingHom ∘ y' = y := by funext i; exact fst_dualLift _ _
    rw [hmap] at hm
    change (fun i => (c i).fst) = inverseIncidenceCoordinates s'.fst
      ((30 : DualNumber K)⁻¹).fst ((5 : DualNumber K)⁻¹).fst
      (s'⁻¹).fst ((s' - 1)⁻¹).fst y at hm
    have he : (fun i => (c i).fst) =
        inverseIncidenceCoordinates s (30 : K)⁻¹ (5 : K)⁻¹ s⁻¹ (s - 1)⁻¹ y := by
      simpa only [fst_inv, h30, h5, fst_inl, fst_sub, fst_one, s', fst_dualLift] using hm
    exact he.trans (inverseIncidenceCoordinates_leftInverse s hs hs1 ![h, b, 1, f])
  have ha : (c 0).fst = h := congrFun hc 0
  have hb : (c 1).fst = b := congrFun hc 1
  have he : (c 2).fst = 1 := congrFun hc 2
  have hf : (c 3).fst = f := congrFun hc 3
  let h' := c 0 * (c 2)⁻¹
  have h'e : h' * c 2 = c 0 := by
    dsimp only [h']
    rw [mul_assoc, TrivSqZeroExt.inv_mul_cancel (by simp [he]), mul_one]
  have hh' : h'.fst = h := by
    simp [h', fst_mul, fst_inv, ha, he]
  let u : Fin 6 → DualNumber K := ![h', c 2, c 1, c 3, s' * c 2, 0]
  have hu : (fun j => (u j).fst) = ![h, 1, b, f, s, 0] := by
    funext j
    fin_cases j <;> simp [u, hh', he, hb, hf, s']
  have hzero := dual_scaledEquation_zero h b f s hjac u hu
  change scaledCubicEquation h' (c 2) (c 1) (c 3) (s' * c 2) 0 = 0 at hzero
  have htuple : ![h' * c 2, c 1, c 2, c 3] = c := by
    rw [h'e]
    funext i
    fin_cases i <;> rfl
  change incidencePencilEquation s' y' = 0
  rw [← hi, ← htuple, incidencePencilEquation_pullback, hzero, mul_zero]

private theorem incidenceCoordinates_e_one_ne_zero (h b f s : K) (hs : s ≠ 0) (hs1 : s ≠ 1) :
    incidenceCoordinates s ![h, b, 1, f] ≠ 0 := by
  let y : Fin 4 → K := incidenceCoordinates s ![h, b, 1, f]
  intro hz
  change y = 0 at hz
  have hi := congrFun (inverseIncidenceCoordinates_leftInverse s hs hs1 ![h, b, 1, f]) 2
  change inverseIncidenceCoordinates s (30 : K)⁻¹ (5 : K)⁻¹ s⁻¹ (s - 1)⁻¹ y 2 = 1 at hi
  rw [hz] at hi
  simp [inverseIncidenceCoordinates] at hi

theorem finiteJacobian_e_one_open_nonsingular (h b f s z : K) (hs : s ≠ 0) (hs1 : s ≠ 1) :
    ¬ FiniteJacobianVanishing ![h, 1, b, f, s, z] := by
  intro hjac
  have hz := finiteChart_z_eq_zero h 1 b f s z one_ne_zero hjac
  subst z
  obtain ⟨ds, dy, hnonzero⟩ := incidencePencil_has_nonzero_lift s hs hs1
    (incidenceCoordinates s ![h, b, 1, f]) (incidenceCoordinates_e_one_ne_zero h b f s hs hs1)
  exact hnonzero (incidencePencil_all_lifts_zero h b f s hs hs1 hjac ds dy)

/-- The complete list of finite Jacobian zeros in the chart `e=1`. -/
theorem finiteJacobian_e_one_iff_all (h b f x z : K) :
    FiniteJacobianVanishing ![h, 1, b, f, x, z] ↔
      (x = 0 ∧ z = 0 ∧ h = 0 ∧ b = 0 ∧ f = 0) ∨
      (x = 1 ∧ z = 0 ∧ h = -5 ∧ b = 0 ∧ f = -1) := by
  constructor
  · intro hs
    by_cases h0 : x = 0
    · exact (finiteJacobian_e_one_iff h b f x z (Or.inl h0)).mp hs
    by_cases h1 : x = 1
    · exact (finiteJacobian_e_one_iff h b f x z (Or.inr h1)).mp hs
    exact False.elim (finiteJacobian_e_one_open_nonsingular h b f x z h0 h1 hs)
  · rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩)
    · exact jacobian_o0
    · exact jacobian_o1

end

end Mumford.Cubic
