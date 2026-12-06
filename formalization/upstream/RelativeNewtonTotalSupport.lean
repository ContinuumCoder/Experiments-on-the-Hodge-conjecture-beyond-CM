import MumfordUpstream.RelativeNewtonWhitneyCriterion

/-! The finite support of a polynomial over the parameter line has the
same minimum on every positive weight as the specialized supports. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Filter Set
open scoped Topology

noncomputable section
set_option maxHeartbeats 2100000

variable {ι : Type*}

/-- An auxiliary complex polynomial with exactly the total support of
the family over the parameter ring. -/
def parameterSupport (P : MvPolynomial ι (Polynomial ℂ)) : MvPolynomial ι ℂ :=
  ∑ a ∈ P.support, monomial a 1

theorem parameterSupport_support (P : MvPolynomial ι (Polynomial ℂ)) :
    (parameterSupport P).support = P.support := by
  classical
  ext a
  rw [mem_support_iff]
  simp [parameterSupport,coeff_monomial]

theorem specialize_support_le (P : MvPolynomial ι (Polynomial ℂ)) (c : ℂ) :
    (P.map (Polynomial.evalRingHom c)).support ⊆ (parameterSupport P).support := by
  rw [parameterSupport_support]
  exact MvPolynomial.support_map_subset _ _

/-- Every actual exponent of the polynomial family appears at some point
of every nonempty complex parameter open. -/
theorem parameterSupport_occurs (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ}
    (hS : IsOpen S) (hNE : S.Nonempty) {a : ι →₀ ℕ} (ha : a ∈ (parameterSupport P).support) :
    ∃ c ∈ S, a ∈ (P.map (Polynomial.evalRingHom c)).support := by
  rw [parameterSupport_support,mem_support_iff] at ha
  have hf := (Polynomial.finite_setOfPred_isRoot ha).countable.dense_compl ℂ
  obtain ⟨c,hcS,hc⟩ := hf.inter_open_nonempty S hS hNE
  refine ⟨c,hcS,mem_support_iff.mpr ?_⟩
  rw [coeff_map]
  change ¬ Polynomial.IsRoot (P.coeff a) c at hc
  exact hc

variable [Fintype ι]

theorem fixedNewton_minimizes_totalSupport (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ}
    (hS : IsOpen S) {c : ℂ} (hc : c ∈ S) (h : ConvenientFixedNewtonFamily S P)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ a ∈ (P.map (Polynomial.evalRingHom c)).support,
      ∀ b ∈ (parameterSupport P).support, Finsupp.weight w a ≤ Finsupp.weight w b := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨a,ha,haw⟩ := (((hm c hc).2.2.1) w hw).2.1
  refine ⟨a,ha,fun b hb => ?_⟩
  obtain ⟨t,ht,hb'⟩ := parameterSupport_occurs P hS ⟨c,hc⟩ hb
  exact haw.trans_le ((((hm t ht).2.2.1) w hw).1 b hb')

theorem fixedNewton_face_nondegenerate (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ}
    {c : ℂ} (hc : c ∈ S) (h : ConvenientFixedNewtonFamily S P)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (a : ι →₀ ℕ) (ha : a ∈ (P.map (Polynomial.evalRingHom c)).support)
    (hm : ∀ b ∈ (P.map (Polynomial.evalRingHom c)).support, Finsupp.weight w a ≤ Finsupp.weight w b)
    (y : ι → ℂ) (hy : ∀ i, y i ≠ 0) :
    ∃ i, eval y (pderiv i (weightedHomogeneousComponent w (Finsupp.weight w a)
      (P.map (Polynomial.evalRingHom c)))) ≠ 0 := by
  obtain ⟨m,h⟩ := h
  obtain ⟨hLower,⟨b,hb,hbw⟩,hND⟩ := ((h c hc).2.2.1) w hw
  rw [le_antisymm ((hm b hb).trans_eq hbw) (hLower a ha)]
  exact hND y hy

#print axioms fixedNewton_minimizes_totalSupport
#print axioms fixedNewton_face_nondegenerate

end
end MumfordUpstream.CubicAmbientTopology
