import MumfordUpstream.CubicDivisorLocalOrientation
import MumfordUpstream.CubicWitnessRegularComplementScheme
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.NormalPairAmbientRestriction
import OAI.AlgebraicGeometry.CycleClass.Thom.Open.NormalNeighborhoodInverse
import OAI.AlgebraicGeometry.CycleClass.Thom.NormalPair.ChangeSource

/-! The actual regular witness pair inherits the normalized complex
normal neighborhoods of its original compact cubic. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory TopologicalSpace Topology AlgebraicGeometry
open CubicAmbientTopology CubicProjectiveTopology CubicRegularAmbient CubicDivisorLocalOrientation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.NormalPairAmbientRestriction.Constructions
open OAI.AlgebraicGeometry.CycleClass.Thom.Open.NormalNeighborhoodInverse.Constructions.PairTransport
open OAI.AlgebraicGeometry.CycleClass.Thom.NormalPair.ChangeSource.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem exists_topologicalWitnessRegularNormalPair (x : cubicRegularTop) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Nonempty (ImmersionNormalPair E ℂ regularCubicInclusion x) := by
  obtain ⟨E,_,_,N,_⟩ := compactCubicDivisorOrientation_germ_eq_positiveNormal x.val x.property
  have hx := (mem_ambientRegularOpen_iff x.val).mpr x.property
  obtain ⟨r,hr,hr₀,hR⟩ := N.exists_restrictRadius_subset ambientRegularOpen
    (ambientRegularOpen.isOpen.mem_nhds hx)
  let P := N.restrictRadius r hr hr₀
  let R := normalPairRestrictAmbient P ambientRegularOpen hR
  have hF : ∀ y ∈ R.neighborhood,
      y ∈ Set.range regularCubicInclusion ↔ y ∈ Set.range (supportInOpen (f := witnessInclusion) ambientRegularOpen) := by
    intro y _
    rw [regularCubicInclusion_range]
    exact (supportInOpen_range ambientRegularOpen y).symm
  have hpoint : regularCubicInclusion x = supportInOpen ambientRegularOpen ⟨x.val,hR P.point_mem_neighborhood⟩ :=
    Subtype.ext rfl
  exact ⟨E,inferInstance,inferInstance,⟨changeSource R regularCubicInclusion x hpoint hF⟩⟩

theorem exists_witnessRegularNormalPair (x : schemeComplexPoints witnessOriginalRegularOver) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Nonempty (ImmersionNormalPair E ℂ (schemeComplexPoints.map witnessRegularDivisorInclusion) x) := by
  let a := witnessOriginalRegularPointHomeomorph.symm x
  let e := witnessRegularAmbientPointHomeomorph
  let i := schemeComplexPoints.map witnessRegularDivisorInclusion
  obtain ⟨E,_,_,⟨N⟩⟩ := exists_topologicalWitnessRegularNormalPair a
  let P := openTransportNormalPair N e e.isOpenEmbedding
  have hpoint : i x = (e ∘ regularCubicInclusion) a := by
    have h := witnessRegularDivisorInclusion_points a
    rw [show witnessOriginalRegularPointHomeomorph a = x from
      witnessOriginalRegularPointHomeomorph.apply_symm_apply x] at h
    exact h
  have hr (z : schemeComplexPoints witnessRegularAmbientOver) :
      z ∈ Set.range i ↔ z ∈ Set.range (e ∘ regularCubicInclusion) := by
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨witnessOriginalRegularPointHomeomorph.symm y,?_⟩
      have h := witnessRegularDivisorInclusion_points (witnessOriginalRegularPointHomeomorph.symm y)
      rw [witnessOriginalRegularPointHomeomorph.apply_symm_apply] at h
      exact h.symm
    · rintro ⟨y,rfl⟩
      exact ⟨witnessOriginalRegularPointHomeomorph y,witnessRegularDivisorInclusion_points y⟩
  exact ⟨E,inferInstance,inferInstance,⟨changeSource P i x hpoint (fun z _ => hr z)⟩⟩

#print axioms exists_topologicalWitnessRegularNormalPair
#print axioms exists_witnessRegularNormalPair

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
