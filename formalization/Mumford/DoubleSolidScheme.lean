import Mumford.DoubleSolidSmooth
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-! The affine coordinate algebras of the quartic double solid are smooth
over the complex numbers. The proof uses the basic opens of the partial
derivatives as standard smooth charts. -/

namespace Mumford.DoubleSolid

open MvPolynomial Algebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Finite ι]

private abbrev equationIdeal (f : MvPolynomial ι ℂ) : Ideal (MvPolynomial ι ℂ) :=
  Ideal.span (Set.range fun _ : Unit => f)

/-- The coordinate ring of the affine hypersurface defined by `f`. -/
abbrev HypersurfaceAlgebra (f : MvPolynomial ι ℂ) := MvPolynomial ι ℂ ⧸ equationIdeal f

def partialClass (f : MvPolynomial ι ℂ) (i : ι) : HypersurfaceAlgebra f :=
  Ideal.Quotient.mk _ (pderiv i f)

private def hypersurfacePresentation (f : MvPolynomial ι ℂ) (i : ι) :
    PreSubmersivePresentation ℂ (HypersurfaceAlgebra f) ι Unit :=
  PreSubmersivePresentation.naive (v := fun _ : Unit => f) (fun _ => i) (fun x y _ => Subsingleton.elim x y)

omit [Finite ι] in
private theorem hypersurfacePresentation_jacobian (f : MvPolynomial ι ℂ) (i : ι) :
    (hypersurfacePresentation f i).jacobian = partialClass f i := by
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique]
  change Ideal.Quotient.mk _ ((hypersurfacePresentation f i).jacobiMatrix () ()) = partialClass f i
  simp [hypersurfacePresentation,partialClass]

theorem hypersurfaceAwayPartial_standardSmooth (f : MvPolynomial ι ℂ) (i : ι) :
    IsStandardSmooth ℂ (Localization.Away (partialClass f i)) := by
  let S := HypersurfaceAlgebra f
  let d := partialClass f i
  let T := Localization.Away d
  let P := hypersurfacePresentation f i
  let Q := PreSubmersivePresentation.localizationAway T d
  refine (show SubmersivePresentation ℂ T (Unit ⊕ ι) (Unit ⊕ Unit) from
    { toPreSubmersivePresentation := Q.comp P
      jacobian_isUnit := ?_ }).isStandardSmooth
  rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def,
    show P.jacobian = d from hypersurfacePresentation_jacobian f i,
    show Q.jacobian = algebraMap S T d from PreSubmersivePresentation.localizationAway_jacobian (S := T) d]
  exact (IsLocalization.Away.algebraMap_isUnit (S := T) d).mul (IsLocalization.Away.algebraMap_isUnit (S := T) d)

private theorem partialClasses_span_top (f : MvPolynomial ι ℂ)
    (h : ∀ y : ι → ℂ, eval y f = 0 → ¬∀ i, eval y (pderiv i f) = 0) :
    Ideal.span (Set.range (partialClass f)) = ⊤ := by
  let I : Ideal (MvPolynomial ι ℂ) := Ideal.span ({f} ∪ Set.range (fun i => pderiv i f))
  have hz : zeroLocus ℂ I = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    rw [show I = _ from rfl, zeroLocus_span] at hy
    have hf : eval y f = 0 := hy f (Or.inl rfl)
    exact h y hf fun i => hy _ (Or.inr ⟨i,rfl⟩)
  have hrad : I.radical = ⊤ := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hz, vanishingIdeal_empty]
  have hI : I = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have hm : 1 ∈ I.radical := by rw [hrad]; trivial
    obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hm
    simpa only [one_pow] using hn
  let q := Ideal.Quotient.mk (equationIdeal f)
  calc
    Ideal.span (Set.range (partialClass f)) = I.map q := by
      rw [show I = _ from rfl, Ideal.map_span, Set.image_union, Set.image_singleton,
        ← Set.range_comp', show q f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span ⟨(),rfl⟩), Ideal.span_union, Ideal.span_singleton_zero, bot_sup_eq]
      rfl
    _ = ⊤ := by rw [hI, Ideal.map_top]

/-- A complex hypersurface whose gradient never vanishes on its zero locus
is smooth as an affine scheme. -/
theorem hypersurfaceAlgebra_smooth (f : MvPolynomial ι ℂ)
    (h : ∀ y : ι → ℂ, eval y f = 0 → ¬∀ i, eval y (pderiv i f) = 0) :
    Smooth ℂ (HypersurfaceAlgebra f) := by
  apply RingHom.smooth_algebraMap.mp
  apply RingHom.smooth_iff_locally_isStandardSmooth.mpr
  refine ⟨Set.range (partialClass f),partialClasses_span_top f h,?_⟩
  rintro d ⟨i,rfl⟩
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmooth_algebraMap]
  exact hypersurfaceAwayPartial_standardSmooth f i

/-- Every affine chart of each general fixed-parameter quartic double
solid is smooth over `ℂ` in the algebraic sense. -/
theorem fixedCover_cofinite_allCharts_smooth (p : Mumford.Cubic.IncidenceIndex → ℂ)
    (hp : Function.Injective p) (m : ℕ) {c : ℂ} (hc : c ≠ 0) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ s ∉ bad, s ≠ 0 ∧ s ≠ 1 ∧
      ∀ a : ℂ, a ≠ 0 → ∀ i, Smooth ℂ
        (HypersurfaceAlgebra (chartEquation i (Mumford.CubicPlaneConfiguration.branchQuarticPencil p (c^m * s) (s-1)) a)) := by
  obtain ⟨bad,hfin,h⟩ := fixedCover_cofinite_allCharts_nonsingular p hp m hc
  refine ⟨bad,hfin,fun s hs => ?_⟩
  obtain ⟨hs₀,hs₁,hjac⟩ := h s hs
  exact ⟨hs₀,hs₁,fun a ha i => hypersurfaceAlgebra_smooth _ (hjac a ha i)⟩

#print axioms hypersurfaceAlgebra_smooth
#print axioms fixedCover_cofinite_allCharts_smooth

end

end Mumford.DoubleSolid
