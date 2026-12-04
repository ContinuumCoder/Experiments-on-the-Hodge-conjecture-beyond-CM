import Mumford.CubicBranchQuarticPencil
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The affine charts of the double cover of projective three-space have
equation `w² = a Q`, where `Q` is the dehomogenized branch quartic and `a`
is a unit. Smoothness follows over the branch from Euler's identity and
off the branch from the derivative in the cover coordinate. -/

namespace Mumford.DoubleSolid

open MvPolynomial TrivSqZeroExt Mumford.Cubic Mumford.CubicPlaneConfiguration

noncomputable section

abbrev BaseCoordinate (p : Fin 4) := {i : Fin 4 // i ≠ p}
abbrev ChartCoordinate (p : Fin 4) := Option (BaseCoordinate p)

def baseLift (p : Fin 4) (y : ChartCoordinate p → ℂ) (i : Fin 4) : ℂ :=
  if h : i = p then 1 else y (some ⟨i,h⟩)

def chartEquation (p : Fin 4) (F : MvPolynomial (Fin 4) ℂ) (a : ℂ) :
    MvPolynomial (ChartCoordinate p) ℂ :=
  X none ^ 2 - C a * bind₁ (fun i => if h : i = p then 1 else X (some ⟨i,h⟩)) F

theorem eval_chartEquation (p : Fin 4) (F : MvPolynomial (Fin 4) ℂ) (a : ℂ)
    (y : ChartCoordinate p → ℂ) :
    eval y (chartEquation p F a) = y none ^ 2 - a * eval (baseLift p y) F := by
  have he : eval y (bind₁ (fun i => if h : i = p then 1 else X (some ⟨i,h⟩)) F) =
      eval (baseLift p y) F := by
    change eval₂Hom (RingHom.id ℂ) y (bind₁ _ F) = eval₂Hom (RingHom.id ℂ) (baseLift p y) F
    rw [eval₂Hom_bind₁]
    apply congrArg (fun x => eval₂Hom (RingHom.id ℂ) x F)
    funext i
    by_cases h : i = p <;> simp [baseLift,h]
  simp [chartEquation, he]

private theorem chartEquation_direction (p : Fin 4) (F : MvPolynomial (Fin 4) ℂ) (a : ℂ)
    (y v : ChartCoordinate p → ℂ) :
    (evalAtDual (chartEquation p F a) y v).snd =
      2 * y none * v none - a * (evalAtDual F (baseLift p y)
        (fun i => if h : i = p then 0 else v (some ⟨i,h⟩))).snd := by
  let t := fun (j : ChartCoordinate p) => dualLift (y j) (v j)
  let u := fun (j : Fin 4) => if h : j = p then 0 else v (some ⟨j,h⟩)
  have he : eval₂ (inlHom ℂ ℂ) t (bind₁ (fun i => if h : i = p then 1 else X (some ⟨i,h⟩)) F) =
      evalAtDual F (baseLift p y) u := by
    change eval₂Hom (inlHom ℂ ℂ) t (bind₁ _ F) = eval₂Hom (inlHom ℂ ℂ) _ F
    rw [eval₂Hom_bind₁]
    apply congrArg (fun x => eval₂Hom (inlHom ℂ ℂ) x F)
    funext i
    by_cases h : i = p <;> simp [t,u,baseLift,h,dualLift]
  change (eval₂ (inlHom ℂ ℂ) t (chartEquation p F a)).snd = _
  simp only [chartEquation,eval₂_sub,eval₂_X,eval₂_mul,eval₂_C,he,snd_sub,pow_two,
    snd_mul,inlHom_apply,fst_inl,snd_inl,smul_eq_mul,op_smul_eq_mul]
  simp only [t,fst_dualLift,snd_dualLift]
  ring

/-- All four genuine dehomogenized hypersurface charts are nonsingular at
each point of the double cover if its homogeneous branch surface is smooth. -/
theorem chart_nonsingular (F : MvPolynomial (Fin 4) ℂ) (hF : F.IsHomogeneous 4)
    (hbranch : ∀ x : Fin 4 → ℂ, x ≠ 0 → eval x F = 0 → ¬∀ i, eval x (pderiv i F) = 0)
    {a : ℂ} (ha : a ≠ 0) (p : Fin 4) (y : ChartCoordinate p → ℂ)
    (hy : eval y (chartEquation p F a) = 0) :
    ¬∀ i, eval y (pderiv i (chartEquation p F a)) = 0 := by
  classical
  intro hD
  have hd (v : ChartCoordinate p → ℂ) : (evalAtDual (chartEquation p F a) y v).snd = 0 := by
    rw [evalAtDual_snd]
    simp [hD]
  let x := baseLift p y
  have hx : x p = 1 := by simp [x,baseLift]
  have hx₀ : x ≠ 0 := fun h => by simp [h] at hx
  have hw := hd (fun j => if j = none then 1 else 0)
  rw [chartEquation_direction] at hw
  have hzero : (fun (i : Fin 4) => if h : i = p then (0 : ℂ) else (if some ⟨i,h⟩ = (none : ChartCoordinate p) then 1 else 0)) = 0 := by
    funext i
    by_cases h : i = p <;> simp [h]
  have hw' : 2 * y none = 0 := by
    rw [hzero,evalAtDual_snd] at hw
    simpa using hw
  have hn : y none = 0 := (mul_eq_zero.mp hw').resolve_left (by norm_num)
  have hB : eval x F = 0 := by
    rw [eval_chartEquation, hn, zero_pow (by decide : 2 ≠ 0),zero_sub,neg_eq_zero] at hy
    exact (mul_eq_zero.mp hy).resolve_left ha
  have hPartial (i : Fin 4) (hi : i ≠ p) : eval x (pderiv i F) = 0 := by
    let v : ChartCoordinate p → ℂ := fun j => if j = some ⟨i,hi⟩ then 1 else 0
    have hv := hd v
    rw [chartEquation_direction,hn, mul_zero, zero_mul,zero_sub,neg_eq_zero,evalAtDual_snd] at hv
    have he (j : Fin 4) : (if h : j = p then 0 else v (some ⟨j,h⟩)) = if j = i then 1 else 0 := by
      by_cases hj : j = p
      · subst j
        simp [hi.symm]
      · simp [hj,v,Subtype.ext_iff]
    simp only [he,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hv
    exact (mul_eq_zero.mp hv).resolve_left ha
  have hE : (∑ i : Fin 4, x i * eval x (pderiv i F)) = 0 := by
    have h := congrArg (eval x) hF.sum_X_mul_pderiv
    simpa [hB,nsmul_eq_mul] using h
  have hPivot : eval x (pderiv p F) = 0 := by
    rw [Finset.sum_eq_single p] at hE
    · simpa [hx] using hE
    · intro i _ hi
      simp [hPartial i hi]
    · simp
  exact hbranch x hx₀ hB (fun i => if h : i = p then h ▸ hPivot else hPartial i h)

private theorem branchLinear_isHomogeneous (p : IncidenceIndex → ℂ) (i : IncidenceIndex) :
    (branchLinearPolynomial p i).IsHomogeneous 1 := by
  rcases i with i | i
  · exact isHomogeneous_X _ _
  · apply IsHomogeneous.sum
    intro j _
    exact isHomogeneous_C_mul_X _ _

theorem branchQuartic_isHomogeneous (p : IncidenceIndex → ℂ) (a b : ℂ) :
    (branchQuarticPencil p a b).IsHomogeneous 4 := by
  have hb (ι : Fin 4 → IncidenceIndex) : (branchQuartic p ι).IsHomogeneous 4 := by
    simpa [branchQuartic] using IsHomogeneous.prod Finset.univ
      (fun i => branchLinearPolynomial p (ι i)) (fun _ => 1) (fun i _ => branchLinear_isHomogeneous p (ι i))
  exact ((hb Sum.inl).C_mul a).add ((hb Sum.inr).C_mul b)

/-- For every fixed nonzero cover parameter, the double solid in the
manuscript is nonsingular in each affine chart away from finitely many
pencil parameters. The assertion allows any additional nonzero scalar
on the right of the double-cover equation. -/
theorem fixedCover_cofinite_allCharts_nonsingular (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (m : ℕ) {c : ℂ} (hc : c ≠ 0) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ s ∉ bad, s ≠ 0 ∧ s ≠ 1 ∧
      ∀ a : ℂ, a ≠ 0 → ∀ i (y : ChartCoordinate i → ℂ),
        eval y (chartEquation i (branchQuarticPencil p (c^m * s) (s-1)) a) = 0 →
        ¬∀ j, eval y (pderiv j (chartEquation i (branchQuarticPencil p (c^m * s) (s-1)) a)) = 0 := by
  obtain ⟨bad,hfin,h⟩ := branchQuarticFixedCover_cofinite_smooth p hp m hc
  refine ⟨bad,hfin,fun s hs => ?_⟩
  obtain ⟨hs₀,hs₁,hbranch⟩ := h s hs
  exact ⟨hs₀,hs₁,fun _a ha i y => chart_nonsingular _ (branchQuartic_isHomogeneous p _ _) hbranch ha i y⟩

#print axioms chart_nonsingular
#print axioms fixedCover_cofinite_allCharts_nonsingular

end

end Mumford.DoubleSolid
