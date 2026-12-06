import MumfordUpstream.CubicWitnessRegularAmbientScheme
import MumfordUpstream.CubicWitnessAlgebraicComplement

/-! The actual algebraic complement as an open of the punctured smooth
ambient scheme used for the ordinary residue comparison. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAmbientTopology CubicProjectiveTopology
open CubicRegularAmbient
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem witnessAlgebraicComplement_le_regularAmbient :
    witnessOriginalAlgebraicComplement ≤ witnessModelOutside := by
  intro y hy h
  change y ∈ witnessCompactPoints at h
  obtain ⟨i,rfl⟩ := h
  let x := compactWitnessPointHomeomorph (compactWitnessSingularPoint i)
  have hX := compactWitnessPointHomeomorph_inclusion (compactWitnessSingularPoint i)
  have hPt : schemeComplexPoints.underlying
      (compactAmbientPointHomeomorph (compactWitnessAmbientSingularPoint i)) =
      witnessFiniteAffineEmbedding (witnessFinitePoint i) := by
    exact (underlying_eq_center _ i).mpr (Homeomorph.symm_apply_apply _ _)
  exact hy ⟨schemeComplexPoints.underlying x,
    (congrArg schemeComplexPoints.underlying hX).trans hPt⟩

/-- The original complement factors through the regular ambient, since
each removed point already belongs to the actual cubic. -/
def witnessOriginalComplementInRegular : witnessOriginalComplementOver ⟶ witnessRegularAmbientOver :=
  Over.homMk (cubicAmbientScheme.homOfLE witnessAlgebraicComplement_le_regularAmbient) (by
    change cubicAmbientScheme.homOfLE witnessAlgebraicComplement_le_regularAmbient ≫
      witnessModelOutside.ι ≫ compactAmbientSchemeOver.hom =
      witnessOriginalAlgebraicComplement.ι ≫ compactAmbientSchemeOver.hom
    rw [← Category.assoc,Scheme.homOfLE_ι])

instance witnessOriginalComplementInRegular_open : IsOpenImmersion witnessOriginalComplementInRegular.left :=
  inferInstanceAs (IsOpenImmersion (cubicAmbientScheme.homOfLE witnessAlgebraicComplement_le_regularAmbient))

theorem witnessOriginalComplementInRegular_comp :
    witnessOriginalComplementInRegular ≫ witnessRegularAmbientInclusion = witnessOriginalComplementInclusion :=
  Over.OverMorphism.ext (Scheme.homOfLE_ι cubicAmbientScheme witnessAlgebraicComplement_le_regularAmbient)

theorem witnessOriginalComplementInRegular_disjoint (x : witnessOriginalRegularOver.left) :
    witnessRegularDivisorInclusion.left x ∉ witnessOriginalComplementInRegular.left.opensRange := by
  intro hx
  change witnessRegularDivisorInclusion.left x ∈ (witnessOriginalComplementInRegular.left.opensRange : Set _) at hx
  rw [Scheme.Hom.coe_opensRange] at hx
  obtain ⟨y,hy⟩ := hx
  have hc := congrArg (fun f : witnessOriginalRegularOver ⟶ compactAmbientSchemeOver => f.left x)
    witnessRegularDivisorInclusion_square
  have ho := congrArg (fun f : witnessOriginalComplementOver ⟶ compactAmbientSchemeOver => f.left y)
    witnessOriginalComplementInRegular_comp
  have he : witnessOriginalComplementInclusion.left y =
      compactWitnessSchemeInclusion.left (witnessOriginalRegularInclusion.left x) :=
    ho.symm.trans ((congrArg (fun a => witnessRegularAmbientInclusion.left a) hy).trans hc)
  exact witnessOriginalAlgebraicComplement_disjoint (witnessOriginalRegularInclusion.left x)
    (he ▸ (show witnessOriginalComplementInclusion.left y ∈ witnessOriginalAlgebraicComplement from y.property))

theorem witnessOriginalComplementInRegular_points (x : ambientComplement) :
    schemeComplexPoints.map witnessOriginalComplementInRegular (witnessOriginalComplementHomeomorph x) =
      witnessRegularAmbientPointHomeomorph ⟨x.val,ambientComplement_le_regularOpen x.property⟩ := by
  apply (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion witnessRegularAmbientInclusion).injective
  change schemeComplexPoints.map (witnessOriginalComplementInRegular ≫ witnessRegularAmbientInclusion)
    (witnessOriginalComplementHomeomorph x) = _
  rw [witnessOriginalComplementInRegular_comp,witnessOriginalComplementHomeomorph_inclusion,
    witnessRegularAmbientPointHomeomorph_toCompact]

/-- On the underlying analytic spaces, the open immersion is exactly
the complement of the closed regular cubic immersion. -/
theorem witnessOriginalComplementInRegular_range :
    Set.range (schemeComplexPoints.map witnessOriginalComplementInRegular) =
      (Set.range (schemeComplexPoints.map witnessRegularDivisorInclusion))ᶜ := by
  ext y
  change (∃ z, schemeComplexPoints.map witnessOriginalComplementInRegular z = y) ↔
    y ∉ Set.range (schemeComplexPoints.map witnessRegularDivisorInclusion)
  let E := witnessRegularAmbientPointHomeomorph
  let w := E.symm y
  have hy : E w = y := E.apply_symm_apply y
  have hR : y ∈ Set.range (schemeComplexPoints.map witnessRegularDivisorInclusion) ↔
      w.val ∈ Set.range witnessInclusion := by
    change y ∈ Set.range (schemeComplexPoints.map witnessRegularDivisorInclusion) ↔
      w ∈ Subtype.val ⁻¹' Set.range witnessInclusion
    rw [← regularCubicInclusion_range]
    refine ⟨?_,?_⟩
    · rintro ⟨a,ha⟩
      let b := witnessOriginalRegularPointHomeomorph.symm a
      have hb : witnessOriginalRegularPointHomeomorph b = a :=
        witnessOriginalRegularPointHomeomorph.apply_symm_apply a
      refine ⟨b,E.injective ?_⟩
      rw [← witnessRegularDivisorInclusion_points b,hb,ha,hy]
    · rintro ⟨b,hb⟩
      refine ⟨witnessOriginalRegularPointHomeomorph b,?_⟩
      rw [witnessRegularDivisorInclusion_points,hb,hy]
  rw [hR]
  refine ⟨?_,?_⟩
  · rintro ⟨z,hz⟩
    let x := witnessOriginalComplementHomeomorph.symm z
    have hx : witnessOriginalComplementHomeomorph x = z :=
      witnessOriginalComplementHomeomorph.apply_symm_apply z
    have he : E ⟨x.val,ambientComplement_le_regularOpen x.property⟩ = E w :=
      (witnessOriginalComplementInRegular_points x).symm.trans (by rw [hx,hz,hy])
    rw [← congrArg Subtype.val (E.injective he)]
    exact x.property
  · intro hx
    let x : ambientComplement := ⟨w.val,hx⟩
    exact ⟨witnessOriginalComplementHomeomorph x,
      (witnessOriginalComplementInRegular_points x).trans hy⟩

#print axioms witnessOriginalComplementInRegular_disjoint
#print axioms witnessOriginalComplementInRegular_points
#print axioms witnessOriginalComplementInRegular_range

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
