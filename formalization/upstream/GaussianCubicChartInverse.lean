import MumfordUpstream.GaussianAlgebraicCubicFamily

/-! The coordinate recovery on the marked Gaussian chart is one-to-one
over a fixed square-root parameter, even at repeated cubic roots. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open Polynomial Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.CubicDivisorTransition
open Mumford.GaussianCubicInfinityChart
open MumfordUpstream.GaussianWeierstrassPointQuotient

noncomputable section

set_option maxHeartbeats 460000

variable {p : IncidenceIndex → ℂ}

private abbrev v (w : BranchFreeWeierstrass p) (j : Fin 4) := w.val.cubic.eval (p (.inl j))
private abbrev a (w : BranchFreeWeierstrass p) := v w 0 / (w.val.s - 1)
private abbrev P (w : BranchFreeWeierstrass p) := ∏ j : Fin 4, v w j
private abbrev D (w : BranchFreeWeierstrass p) := P w * w.val.s ^ 2 * (w.val.s - 1)

private theorem a_nonzero (w : BranchFreeWeierstrass p) : a w ≠ 0 :=
  div_ne_zero (w.property.2.2.1 (.inl 0)) (sub_ne_zero.mpr w.property.2.2.2.2.1)

private theorem D_nonzero (w : BranchFreeWeierstrass p) : D w ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => w.property.2.2.1 (.inl i)))
    (pow_ne_zero _ w.property.2.2.2.1)) (sub_ne_zero.mpr w.property.2.2.2.2.1)

private def normalizedPolynomial (w : BranchFreeWeierstrass p) : ℂ[X] :=
  C (a w)⁻¹ * w.val.cubic

private theorem normalizedPolynomial_eval (w : BranchFreeWeierstrass p) (j : Fin 4) :
    (normalizedPolynomial w).eval (p (.inl j)) = v w j / a w := by
  simp [normalizedPolynomial, div_eq_mul_inv, mul_comm]

private theorem normalizedPolynomial_coeff (w : BranchFreeWeierstrass p) :
    (normalizedPolynomial w).coeff 3 = (a w)⁻¹ := by
  have h : w.val.cubic.coeff 3 = 1 := by
    rw [← w.property.2.1]
    exact w.property.1.coeff_natDegree
  rw [normalizedPolynomial, coeff_C_mul, h, mul_one]

private theorem normalizedPolynomial_interpolation (hp : Function.Injective p) (w : BranchFreeWeierstrass p) :
    normalizedPolynomial w =
      Lagrange.interpolate Finset.univ (p ∘ Sum.inl) (fun j => v w j / a w) := by
  have hd : (normalizedPolynomial w).natDegree ≤ 3 := by
    rw [normalizedPolynomial]
    exact (natDegree_C_mul_le _ _).trans w.property.2.1.le
  apply Lagrange.eq_interpolate_of_eval_eq _ (hp.comp Sum.inl_injective).injOn
  · simpa using (degree_le_of_natDegree_le hd).trans_lt (by norm_num : (3 : WithBot ℕ) < 4)
  · intro j _
    exact normalizedPolynomial_eval w j

/-- The recovered marked coordinates distinguish points over their fixed
square-root parameter. Normalizing the monic polynomial removes the
projective scaling ambiguity in its incidence coordinates. -/
theorem cubicCoordinates_injective_over_root (hp : Function.Injective p)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0)
    {w w' : BranchFreeWeierstrass p} (u : ℂ)
    (hu : u ^ 2 = originalParameterValue w) (hu' : u ^ 2 = originalParameterValue w')
    (hs : w.val.s = w'.val.s)
    (hk : cubicBaseCoordinate w = cubicBaseCoordinate w')
    (hb : cubicLinearCoordinate w = cubicLinearCoordinate w')
    (hf : cubicFibreCoordinate w = cubicFibreCoordinate w')
    (hz : cubicCoveringCoordinate w u = cubicCoveringCoordinate w' u) : w = w' := by
  have hr (z : BranchFreeWeierstrass p) :
      infinityIncidence (branchPlaneRows p) (cubicBaseCoordinate z) (cubicLinearCoordinate z)
        (cubicFibreCoordinate z) z.val.s = fun j => v z j / a z :=
    infinityIncidence_recover (branchPlaneRows p) (v z) z.val.s (z.property.2.2.1 (.inl 0))
      z.property.2.2.2.1 z.property.2.2.2.2.1 hdet
  have hv : (fun j => v w j / a w) = (fun j => v w' j / a w') := by
    calc
      _ = infinityIncidence (branchPlaneRows p) (cubicBaseCoordinate w) (cubicLinearCoordinate w)
          (cubicFibreCoordinate w) w.val.s := (hr w).symm
      _ = infinityIncidence (branchPlaneRows p) (cubicBaseCoordinate w') (cubicLinearCoordinate w')
          (cubicFibreCoordinate w') w'.val.s := by rw [hs, hk, hb, hf]
      _ = _ := hr w'
  have hN : normalizedPolynomial w = normalizedPolynomial w' := by
    rw [normalizedPolynomial_interpolation hp w, normalizedPolynomial_interpolation hp w', hv]
  have haInv : (a w)⁻¹ = (a w')⁻¹ := by
    have h := congrArg (fun F : ℂ[X] => F.coeff 3) hN
    simpa only [normalizedPolynomial_coeff] using h
  have ha : a w = a w' := inv_injective haInv
  have hF : w.val.cubic = w'.val.cubic := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (inv_ne_zero (a_nonzero w)))
    simpa only [normalizedPolynomial, ← ha] using hN
  have hd : D w = D w' := by
    change (∏ j : Fin 4, w.val.cubic.eval (p (.inl j))) * w.val.s ^ 2 * (w.val.s - 1) =
      (∏ j : Fin 4, w'.val.cubic.eval (p (.inl j))) * w'.val.s ^ 2 * (w'.val.s - 1)
    rw [hF, hs]
  have hx : w.val.x = w'.val.x := by
    have h := hu.symm.trans hu'
    change w.val.x / D w = w'.val.x / D w' at h
    rw [hd] at h
    exact (div_left_inj' (D_nonzero w')).mp h
  have hu₀ : u ≠ 0 := by
    intro he
    exact originalParameterValue_ne_zero w (hu.symm.trans (by rw [he]; simp))
  have hy : w.val.y = w'.val.y := by
    change w.val.y / (D w * u * (w.val.s * (w.val.s - 1)) * a w ^ 2) =
      w'.val.y / (D w' * u * (w'.val.s * (w'.val.s - 1)) * a w' ^ 2) at hz
    rw [hd, hs, ha] at hz
    apply (div_left_inj' _).mp hz
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (D_nonzero w') hu₀)
      (mul_ne_zero w'.property.2.2.2.1 (sub_ne_zero.mpr w'.property.2.2.2.2.1)))
      (pow_ne_zero _ (a_nonzero w'))
  exact Subtype.ext (WeierstrassPoint.ext hF hs hx hy)

/-- The original branch-free chart is recovered from a cubic chart
point on the open where the marked incidence forms and the cubic
leading coefficient are nonzero. -/
theorem exists_cubicCoordinates_preimage (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0)
    (u k b f s z : ℂ) (hu : u ≠ 0) (hs : s ≠ 0) (hs₁ : s ≠ 1)
    (he : infinityEquation (coefficients (branchPlaneRows p) (u ^ 4)) k 1 b f s z = 0)
    (hmarks : ∀ j, (Lagrange.interpolate Finset.univ (p ∘ Sum.inl)
      (infinityIncidence (branchPlaneRows p) k b f s)).eval (p j) ≠ 0)
    (hleading : (Lagrange.interpolate Finset.univ (p ∘ Sum.inl)
      (infinityIncidence (branchPlaneRows p) k b f s)).coeff 3 ≠ 0) :
    ∃ w : BranchFreeWeierstrass p, originalParameterValue w = u ^ 2 ∧ w.val.s = s ∧
      cubicBaseCoordinate w = k ∧ cubicLinearCoordinate w = b ∧
      cubicFibreCoordinate w = f ∧ cubicCoveringCoordinate w u = z := by
  let C₀ := branchPlaneRows p
  let V := infinityIncidence C₀ k b f s
  let F₀ := Lagrange.interpolate Finset.univ (p ∘ Sum.inl) V
  let a₀ := (F₀.coeff 3)⁻¹
  let F := C a₀ * F₀
  let P₀ := ∏ j : Fin 4, V j
  let Q₀ := ∏ j : Fin 4, evalRow C₀ j V
  let P₁ := ∏ j : Fin 4, F.eval (p (.inl j))
  let Q₁ := ∏ j : Fin 4, F.eval (p (.inr j))
  let c := u ^ 2
  let S := s * (s - 1)
  let d := P₁ * s ^ 2 * (s - 1)
  let xx := c * d
  let yy := z * (d * u * S * a₀ ^ 2)
  have ha₀ : a₀ ≠ 0 := inv_ne_zero hleading
  have hP (j : Fin 4) : F.eval (p (.inl j)) = a₀ * V j := by
    simpa only [F, eval_mul, eval_C, F₀, branchInterpolation_at_first_points p hp] using
      (rfl : a₀ * V j = a₀ * V j)
  have hQ (j : Fin 4) : F.eval (p (.inr j)) = a₀ * evalRow C₀ j V := by
    rw [show F = C a₀ * F₀ from rfl, eval_mul, eval_C]
    exact congrArg (a₀ * ·) (branchPlaneRows_interpolation p V j)
  have hP₁ : P₁ = a₀ ^ 4 * P₀ := by
    simp only [P₁, P₀, hP, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hQ₁ : Q₁ = a₀ ^ 4 * Q₀ := by
    simp only [Q₁, Q₀, hQ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have H := infinityEquation_incidence C₀ h₀ h₁ k b f s (u ^ 4) z
  dsimp only at H
  rw [he, mul_zero, eq_comm, sub_eq_zero, show u ^ 4 = c ^ 2 by dsimp [c]; ring] at H
  have hz : S * (a₀ ^ 2 * z) ^ 2 = c ^ 2 * P₁ * s + Q₁ * (s - 1) := by
    calc
      _ = a₀ ^ 4 * (S * z ^ 2) := by ring
      _ = a₀ ^ 4 * (c ^ 2 * P₀ * s + Q₀ * (s - 1)) := congrArg (a₀ ^ 4 * ·) H
      _ = _ := by rw [hP₁, hQ₁]; ring
  have hY : yy ^ 2 = gaussianFixedRadicand P₁ Q₁ s c := by
    rw [gaussianFixedRadicand_factor, show P₁ * s ^ 2 * (s - 1) = d from rfl]
    calc
      _ = d ^ 2 * (c * S * (S * (a₀ ^ 2 * z) ^ 2)) := by dsimp only [yy, c]; ring
      _ = _ := by rw [hz]; dsimp only [S]; ring
  have heq : yy ^ 2 = xx ^ 3 + ((∏ j : IncidenceIndex, F.eval (p j)) * (s ^ 3 * (s - 1) ^ 3)) * xx := by
    rw [Fintype.prod_sum_type, hY, gaussianFixedRadicand]
    change _ = xx ^ 3 + ((P₁ * Q₁) * (s ^ 3 * (s - 1) ^ 3)) * xx
    dsimp only [xx, d]
    ring
  have hMarked (j : IncidenceIndex) : F.eval (p j) ≠ 0 := by
    rw [show F = C a₀ * F₀ from rfl, eval_mul, eval_C]
    exact mul_ne_zero ha₀ (hmarks j)
  have h3 : F.coeff 3 = 1 := by
    rw [show F = C a₀ * F₀ from rfl, coeff_C_mul]
    exact inv_mul_cancel₀ hleading
  have hd₀ : F₀.natDegree ≤ 3 := by
    have hd := Lagrange.degree_interpolate_le V (s := Finset.univ) (hp.comp Sum.inl_injective).injOn
    change F₀.degree ≤ ((Finset.univ : Finset (Fin 4)).card - 1 : ℕ) at hd
    exact natDegree_le_of_degree_le hd
  have hdF : F.natDegree = 3 :=
    le_antisymm ((natDegree_C_mul_le _ _).trans hd₀) (le_natDegree_of_ne_zero (h3 ▸ one_ne_zero))
  have hm : F.Monic := (F.coeff_natDegree.symm.trans (hdF.symm ▸ h3))
  have hd : d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hMarked (.inl i)))
      (pow_ne_zero _ hs)) (sub_ne_zero.mpr hs₁)
  let w : BranchFreeWeierstrass p :=
    ⟨⟨F, s, xx, yy, heq⟩, hm, hdF, hMarked, hs, hs₁, mul_ne_zero (pow_ne_zero _ hu) hd⟩
  have ha : a w = a₀ := by
    change F.eval (p (.inl 0)) / (s - 1) = a₀
    rw [hP]
    exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr hs₁)
  have hV : (fun j => v w j / a w) = V := by
    funext j
    change F.eval (p (.inl j)) / a w = V j
    rw [hP, ha, mul_div_cancel_left₀ _ ha₀]
  have hi := infinityIncidence_recover C₀ (v w) s (hMarked (.inl 0)) hs hs₁ hdet
  change infinityIncidence C₀ (cubicBaseCoordinate w) (cubicLinearCoordinate w)
    (cubicFibreCoordinate w) s = fun j => v w j / a w at hi
  have ht : (cubicBaseCoordinate w, cubicLinearCoordinate w, cubicFibreCoordinate w) = (k, b, f) :=
    infinityIncidence_injective C₀ s hs hdet (hi.trans hV)
  refine ⟨w, ?_, rfl, congrArg Prod.fst ht, congrArg (fun t => t.2.1) ht,
    congrArg (fun t => t.2.2) ht, ?_⟩
  · change (c * d) / d = c
    exact mul_div_cancel_right₀ _ hd
  · change (z * (d * u * S * a₀ ^ 2)) / (d * u * S * a w ^ 2) = z
    rw [ha]
    exact mul_div_cancel_right₀ _
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hu) (mul_ne_zero hs (sub_ne_zero.mpr hs₁)))
        (pow_ne_zero _ ha₀))

/-- The interpolation at the first four branch points recovers the
Gaussian cubic with its leading coefficient equal to the reciprocal of \(a\). -/
theorem recoveredChartInterpolation (hp : Function.Injective p)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0) (w : BranchFreeWeierstrass p) :
    let V := infinityIncidence (branchPlaneRows p) (cubicBaseCoordinate w) (cubicLinearCoordinate w)
      (cubicFibreCoordinate w) w.val.s
    Lagrange.interpolate Finset.univ (p ∘ Sum.inl) V =
      C (w.val.cubic.eval (p (.inl 0)) / (w.val.s - 1))⁻¹ * w.val.cubic := by
  let V := infinityIncidence (branchPlaneRows p) (cubicBaseCoordinate w) (cubicLinearCoordinate w)
    (cubicFibreCoordinate w) w.val.s
  have hV : V = fun j => v w j / a w :=
    infinityIncidence_recover (branchPlaneRows p) (v w) w.val.s (w.property.2.2.1 (.inl 0))
      w.property.2.2.2.1 w.property.2.2.2.2.1 hdet
  change Lagrange.interpolate Finset.univ (p ∘ Sum.inl) V = normalizedPolynomial w
  rw [hV]
  exact (normalizedPolynomial_interpolation hp w).symm

/-- An actual Gaussian point has precisely the required nonvanishing
incidence coordinates on the cubic chart. -/
theorem recoveredChartMarkers (hp : Function.Injective p)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0) (w : BranchFreeWeierstrass p) :
    let V := infinityIncidence (branchPlaneRows p) (cubicBaseCoordinate w) (cubicLinearCoordinate w)
      (cubicFibreCoordinate w) w.val.s
    let F := Lagrange.interpolate Finset.univ (p ∘ Sum.inl) V
    (∀ j, F.eval (p j) ≠ 0) ∧ F.coeff 3 ≠ 0 := by
  let V := infinityIncidence (branchPlaneRows p) (cubicBaseCoordinate w) (cubicLinearCoordinate w)
    (cubicFibreCoordinate w) w.val.s
  let F := Lagrange.interpolate Finset.univ (p ∘ Sum.inl) V
  have hF : F = normalizedPolynomial w := recoveredChartInterpolation hp hdet w
  change (∀ j, F.eval (p j) ≠ 0) ∧ F.coeff 3 ≠ 0
  rw [hF, normalizedPolynomial_coeff]
  refine ⟨fun j => ?_, inv_ne_zero (a_nonzero w)⟩
  rw [normalizedPolynomial, eval_mul, eval_C]
  exact mul_ne_zero (inv_ne_zero (a_nonzero w)) (w.property.2.2.1 j)

#print axioms cubicCoordinates_injective_over_root
#print axioms exists_cubicCoordinates_preimage
#print axioms recoveredChartMarkers

end

end MumfordUpstream.GaussianCompactCubicChart
