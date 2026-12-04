import MumfordUpstream.CubicBranchParameterFibres
import MumfordUpstream.CubicPeriodBranchSlice

/-! A joint cubic open gives a branch restriction that retains the
cofinite good locus in every fixed-branch parameter line. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.Cubic

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- One branch restriction selects the parameters for which the original
Gaussian family meets the good joint open at all but finitely many values
of its base coordinate. The same restriction works after any power base
change. -/
theorem exists_periodBranchRestriction_of_jointPrincipalOpen
    (f : MvPolynomial CubicBranchParameterIndex ℂ) (hf : f ≠ 0) :
    ∃ r : PeriodBranchRestriction, ∀ t : CubicBranchParameter,
      r.certifies t → eval t f ≠ 0 ∧ ∀ m : ℕ, 0 < m →
        ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
          c ≠ 0 ∧ eval (Sum.elim t.points (fun _ => c ^ m)) f ≠ 0 := by
  obtain ⟨g,hg,hGood⟩ := branchSpecialization_cofinite_power f hf
  let b : MvPolynomial CubicBranchParameterIndex ℂ := rename Sum.inl g
  have hb : b ≠ 0 := by
    intro hz
    apply hg
    apply rename_injective (Sum.inl : IncidenceIndex → CubicBranchParameterIndex) Sum.inl_injective
    simpa only [b, map_zero] using hz
  refine ⟨some ⟨f*b,mul_ne_zero hf hb⟩, fun t ht => ?_⟩
  obtain ⟨_,h⟩ := ht
  rw [map_mul,mul_ne_zero_iff] at h
  refine ⟨h.1,fun m hm => hGood t.points ?_ m hm⟩
  simpa only [b,eval_rename,CubicBranchParameter.points,Function.comp_def] using h.2

#print axioms exists_periodBranchRestriction_of_jointPrincipalOpen

end
end MumfordUpstream.CubicAmbientTopology

