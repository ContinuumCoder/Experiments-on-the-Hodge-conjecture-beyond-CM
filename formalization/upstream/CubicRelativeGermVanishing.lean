import MumfordUpstream.CubicRelativePointSigns
import MumfordUpstream.CubicNormalSupportSheaf

/-! # Only the two singular points detect relative classes in degree six -/

namespace MumfordUpstream.CubicRelativeGermVanishing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.CubicRelativePurity MumfordUpstream.CubicNormalSupportSheaf
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.CubicRelativePointSigns
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev X := ambientTop
private abbrev F := ambientDivisorCohomologySheaf 6

/-- The degree-six relative cohomology sheaf is supported on the two actual singular points. -/
theorem compactRelativeSixStalk_isZero_off_points (x : X)
    (hx : x ∉ Set.range compactWitnessAmbientSingularPoint) : IsZero (F.presheaf.stalk x) := by
  by_cases h : x ∈ range witnessInclusion
  · obtain ⟨a, rfl⟩ := h
    rcases compactWitness_regular_or_singular a with ⟨u, rfl⟩ | ⟨i, rfl⟩
    · exact (ambientDivisorCohomologySheafStalkIso 6 (witnessInclusion u.val)).isZero_iff.mpr
        (compactWitnessRelativeCohomologyStalk_isZero u.val u.property 6 (by decide))
    · exact False.elim (hx ⟨i, rfl⟩)
  · exact compactCubicRelativeStalk_isZero_off 6 x h

/-- Vanishing of a global section of the degree-six relative cohomology sheaf
is detected by the germs at the two singular points. -/
theorem compactRelativeSixSection_zero_iff_points (s : F.presheaf.obj (op (⊤ : Opens X))) :
    s = 0 ↔ ∀ i : Fin 2, F.presheaf.germ ⊤ (compactWitnessAmbientSingularPoint i) (by trivial) s = 0 := by
  constructor
  · rintro rfl i
    exact map_zero _
  · intro hs
    apply TopCat.Presheaf.section_ext F
    intro x hx
    rw [map_zero]
    by_cases h : x ∈ Set.range compactWitnessAmbientSingularPoint
    · obtain ⟨i, rfl⟩ := h
      exact hs i
    · have z := compactRelativeSixStalk_isZero_off_points x h
      have hz : F.presheaf.germ ⊤ x hx = 0 := z.eq_of_tgt _ _
      exact (ConcreteCategory.congr_hom hz s).trans rfl

/-- Vanishing of the actual relative class section is equivalent to vanishing
of its two relative singular cohomology germs. -/
theorem compactRelativeSixClass_zero_iff_points
    (r : relativeSingularCohomology (ModuleCat.of ℚ ℚ) X ambientComplement 6) :
    globalRelativeClass 6 r = 0 ↔ ∀ i : Fin 2, compactRelativePointGerm i 6 r = 0 :=
  compactRelativeSixSection_zero_iff_points (globalRelativeClass 6 r)

#print axioms compactRelativeSixClass_zero_iff_points

end

end MumfordUpstream.CubicRelativeGermVanishing
