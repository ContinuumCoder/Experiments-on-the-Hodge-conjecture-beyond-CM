import MumfordUpstream.QuarticAxisComplexPeriod
import Mathlib.FieldTheory.Separable

/-! A certified Newton-axis quartic is squarefree. Ordering its roots
by a closest pair gives the closed contour in the original coordinates. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Polynomial Set
open Mumford.Cubic MumfordUpstream.CubicAnalyticJets
open scoped ContDiff

noncomputable section
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

private theorem quartic_separable (F : ℂ[X])
    (hSimple : ∀ u : ℂ, F.derivative.eval u = 0 → F.eval u ≠ 0) : F.Separable := by
  classical
  have hF : F ≠ 0 := by
    intro h
    have hn := hSimple 0
    rw [h,derivative_zero,eval_zero] at hn
    exact hn rfl rfl
  apply (nodup_roots_iff_of_splits hF (IsAlgClosed.splits F)).mp
  rw [Multiset.nodup_iff_count_le_one]
  intro u
  rw [count_roots]
  apply le_of_not_gt
  intro hm
  obtain ⟨h₁,h₂⟩ := (one_lt_rootMultiplicity_iff_isRoot hF).mp hm
  exact hSimple u h₂ h₁

private theorem quartic_closest_roots (F : ℂ[X]) (hdeg : F.natDegree = 4) (hF : F.Separable) :
    ∃ r : Fin 4 → ℂ, Function.Injective r ∧
      (∀ j, j ≠ 0 → ‖r 1 - r 0‖ ≤ ‖r j - r 0‖) ∧
      ∀ x : ℂ, F.eval x = F.leadingCoeff * (x - r 0) * (x - r 1) * (x - r 2) * (x - r 3) := by
  classical
  let S := F.roots.toFinset
  have hS : S.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hF),← (IsAlgClosed.splits F).natDegree_eq_card_roots,hdeg]
  let e : Fin 4 ≃ S := (Finset.equivFinOfCardEq hS).symm
  let y (j : Fin 4) : ℂ := e j
  have hy : Function.Injective y := Subtype.val_injective.comp e.injective
  let T : Set (Fin 4 × Fin 4) := {p | p.1 ≠ p.2}
  obtain ⟨p,hp,hMin⟩ := Set.exists_min_image T (fun p => ‖y p.2 - y p.1‖) T.toFinite
    (show T.Nonempty from ⟨(0,1),by decide⟩)
  let a := Equiv.swap 0 p.1
  let b := Equiv.swap 1 (a.symm p.2)
  let g := b.trans a
  have ha : a 0 = p.1 := Equiv.swap_apply_left _ _
  have hb₀ : 0 ≠ a.symm p.2 := by
    intro h
    exact hp (ha.symm.trans ((congrArg a h).trans (a.apply_symm_apply _)))
  have hg₀ : g 0 = p.1 := by
    change a (b 0) = p.1
    rw [show b 0 = 0 from Equiv.swap_apply_of_ne_of_ne (by decide) hb₀,ha]
  have hg₁ : g 1 = p.2 := by
    change a (b 1) = p.2
    rw [show b 1 = a.symm p.2 from Equiv.swap_apply_left _ _,a.apply_symm_apply]
  let r := y ∘ g
  refine ⟨r,hy.comp g.injective,fun j hj => ?_,fun x => ?_⟩
  · have h := hMin (g 0,g j) (show (g 0,g j) ∈ T from fun h => hj (g.injective h).symm)
    simpa only [r,Function.comp_apply,hg₀,hg₁] using h
  · rw [(IsAlgClosed.splits F).eval_eq_prod_roots]
    have hmult : (F.roots.map (x - ·)).prod = ∏ u ∈ S, (x-u) := by
      change (F.roots.map (x - ·)).prod = (S.val.map (x - ·)).prod
      rw [show S.val = F.roots from (Multiset.toFinset_val _).trans ((nodup_roots hF).dedup)]
    rw [hmult]
    have hprod : (∏ u ∈ S, (x-u)) = ∏ j : Fin 4, (x-r j) := by
      rw [← Finset.prod_coe_sort S]
      exact (Fintype.prod_equiv (g.trans e) (fun j => x-r j) (fun u : S => x-(u : ℂ))
        (fun _ => rfl)).symm
    rw [hprod,Fin.prod_univ_four]
    ring

/-- Every quartic with four simple roots has an actual nonzero smooth
closed period on its double cover away from the branch locus and zero. -/
theorem hasQuarticAxisPeriod_of_simple (δ : ℂ) (φ : ℂ[X]) (hdeg : φ.natDegree = 4)
    (hSimple : ∀ u : ℂ, φ.derivative.eval u = 0 → φ.eval u + δ ≠ 0) :
    HasQuarticAxisPeriod δ φ := by
  let F := φ + Polynomial.C δ
  have hF : F.Separable := quartic_separable F (by
    intro u h
    simpa [F] using hSimple u (by simpa [F] using h))
  obtain ⟨r,hr,hMin,hFact⟩ := quartic_closest_roots F (by simpa [F] using hdeg) hF
  let a := r 0
  let l := r 1 - a
  have hl : l ≠ 0 := sub_ne_zero.mpr (hr.ne (by decide : (1 : Fin 4) ≠ 0))
  let c := (r 2-a)/l
  let d := (r 3-a)/l
  have hc : 1 ≤ ‖c‖ := by
    dsimp only [c]
    rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr hl),one_mul]
    exact hMin 2 (by decide)
  have hd : 1 ≤ ‖d‖ := by
    dsimp only [d]
    rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr hl),one_mul]
    exact hMin 3 (by decide)
  have hc₁ : c ≠ 1 := by
    intro h
    have h' := (div_eq_iff hl).mp h
    rw [one_mul] at h'
    exact hr.ne (by decide : (2 : Fin 4) ≠ 1) (sub_left_inj.mp h')
  have hd₁ : d ≠ 1 := by
    intro h
    have h' := (div_eq_iff hl).mp h
    rw [one_mul] at h'
    exact hr.ne (by decide : (3 : Fin 4) ≠ 1) (sub_left_inj.mp h')
  have hc₀ : c ≠ 0 := by intro h; rw [h,norm_zero] at hc; norm_num at hc
  have hd₀ : d ≠ 0 := by intro h; rw [h,norm_zero] at hd; norm_num at hd
  have hL : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hF.ne_zero
  obtain ⟨ℓ,hℓsq⟩ := IsAlgClosed.exists_pow_nat_eq (F.leadingCoeff * l^4 * c * d) (by decide : 0 < (2 : ℕ))
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hℓsq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hL (pow_ne_zero _ hl)) hc₀) hd₀ hℓsq.symm
  obtain ⟨Q,z,hQp,hzp,hQ,hz,hE,hP⟩ := normalizedQuartic_exists_period c d (-a/l) ℓ hc hd hc₁ hd₁ hℓ
  let q (t : ℝ) := a + l * Q t
  refine ⟨q,z,(fun t => by simp [q,hQp t]),hzp,contDiff_const.add (contDiff_const.mul hQ),hz,fun t => ?_,?_⟩
  · obtain ⟨ht,hQnz,hznz⟩ := hE t
    have hqnz : q t ≠ 0 := fun h =>
      hQnz ((eq_div_iff hl).mpr (by dsimp [q] at h; linear_combination h))
    refine ⟨?_,hqnz,hznz⟩
    have hq₂ : q t - r 2 = l * (Q t - c) := by
      dsimp [q,c]
      field_simp [hl]
      ring
    have hq₃ : q t - r 3 = l * (Q t - d) := by
      dsimp [q,d]
      field_simp [hl]
      ring
    have hq₀ : q t - r 0 = l * Q t := by dsimp [q,a]; ring
    have hq₁ : q t - r 1 = l * (Q t - 1) := by dsimp [q,l,a]; ring
    have h := hFact (q t)
    rw [hq₀,hq₁,hq₂,hq₃] at h
    have he : F.eval (q t) = φ.eval (q t) + δ := by simp [F]
    rw [ht,hℓsq,add_assoc,← he,h]
    field_simp [hc₀,hd₀]
    ring
  · have he (t : ℝ) : deriv q t = l * deriv Q t :=
      (((hQ.differentiable (by simp) t).hasDerivAt.const_mul l).const_add a).deriv
    simp_rw [he,mul_div_assoc,intervalIntegral.integral_const_mul]
    exact mul_ne_zero hl hP

/-- The certified Newton-face edge conditions give the period input
required by the moving ordinary Betti jet tests. -/
theorem quarticFace_hasAxisPeriod {δ : ℂ} {f : NewtonAxis → ℂ[X]} (h : QuarticFaceTests δ f)
    (a : NewtonAxis) : HasQuarticAxisPeriod δ (f a) :=
  hasQuarticAxisPeriod_of_simple δ (f a) (h.degree a) (fun u hu => by simpa [add_comm] using h.edge a u hu)

#print axioms hasQuarticAxisPeriod_of_simple
#print axioms quarticFace_hasAxisPeriod

end
end MumfordUpstream.CubicFacetPoleResidues
