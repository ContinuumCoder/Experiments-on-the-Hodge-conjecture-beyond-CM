import MumfordUpstream.CubicWitnessStrictIntegral
import MumfordUpstream.CubicWitnessOutsideRegularPoint
import MumfordUpstream.CubicCompactPivotRegularLocus
import OAI.AlgebraicGeometry.Comparison.Betti.SeparatedPointTopology
import OAI.AlgebraicGeometry.Comparison.Betti.Analytic.Naturality

/-! The punctured analytic witness is the actual complex point space of
the smooth algebraic open obtained by removing the two centers. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicBaseProjection CubicCompactPivotChart
open CubicAmbientTopology CubicProjectiveTopology
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.PiExponent.ProjectiveLine (structureMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

private abbrev A := witnessCoefficients
private abbrev d := cubicDivisorToAmbient A
private abbrev s := cubicDivisorProjection A ≫ structureMap ℂ
private abbrev O := d ⁻¹ᵁ witnessModelOutside

def witnessOriginalRegularOver : Over (Spec (.of ℂ)) := Over.mk (O.ι ≫ s)

/-- The original regular algebraic open included in the original cubic. -/
def witnessOriginalRegularInclusion : witnessOriginalRegularOver ⟶ compactWitnessSchemeOver :=
  Over.homMk O.ι rfl

instance witnessOriginalRegularInclusion_isOpenImmersion :
    IsOpenImmersion witnessOriginalRegularInclusion.left :=
  inferInstanceAs (IsOpenImmersion O.ι)

private abbrev j := witnessOriginalRegularInclusion

instance witnessOriginalRegular_smooth : Smooth witnessOriginalRegularOver.hom := by
  let : IsProper s := cubicDivisor_proper A
  let : LocallyOfFinitePresentation s := (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := s)).mpr inferInstance
  let : LocallyOfFinitePresentation (O.ι ≫ s) := inferInstance
  change Smooth (O.ι ≫ s)
  apply smooth_of_closedPoint_smoothLocus
  intro w hw
  let p := w ≫ O.ι
  have hp : (p ≫ d) ≫ cubicAmbientToComplex = 𝟙 _ := by
    rw [cubicAmbient_structure_eq, Category.assoc]
    exact hw
  have ho : (p ≫ d) (IsLocalRing.closedPoint ℂ) ∉ witnessCompactPoints :=
    (w (IsLocalRing.closedPoint ℂ)).property
  obtain ⟨z,hz,hr,he⟩ := witnessOriginalPoint_analytic_regular p hp ho
  have hM := mem_smoothLocus_of_analytic_regular A p hz hr he
  rw [show (default : ↥(Spec (.of ℂ))) = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _] at hM
  change w (IsLocalRing.closedPoint ℂ) ∈ O.ι ⁻¹ᵁ s.smoothLocus at hM
  rwa [Scheme.Hom.preimage_smoothLocus_eq] at hM

instance witnessOriginalRegular_isIntegral : IsIntegral witnessOriginalRegularOver.left := by
  let : IsIntegral (cubicDivisorScheme A) := witnessCompactCubic_isIntegral
  obtain ⟨y⟩ := nonempty_witnessCubicOutside
  have hx : pullback.snd witnessModelOutside.ι d y ∈ O := by
    change (pullback.snd witnessModelOutside.ι d ≫ d) y ∈ witnessModelOutside
    rw [← pullback.condition]
    exact (pullback.fst witnessModelOutside.ι d y).property
  let : Nonempty O.toScheme := ⟨⟨_,hx⟩⟩
  change IsIntegral O.toScheme
  exact isIntegral_of_isOpenImmersion O.ι

private theorem nativePoint_avoids_centers_iff (x : CompactWitness) :
    schemeComplexPoints.underlying (compactWitnessPointHomeomorph x) ∈ O ↔
      x ∈ compactWitnessRegularOpen := by
  let cp := IsLocalRing.closedPoint ℂ
  let a := compactAmbientPointHomeomorph (witnessInclusion x)
  have hUnder : d (schemeComplexPoints.underlying (compactWitnessPointHomeomorph x)) = a.left cp := by
    have h := compactWitnessPointHomeomorph_inclusion x
    change (compactWitnessPointHomeomorph x ≫ compactWitnessSchemeInclusion) = a at h
    change d ((compactWitnessPointHomeomorph x).left schemeComplexPoints.basePoint) = _
    rw [show schemeComplexPoints.basePoint = cp from Subsingleton.elim _ _]
    change ((compactWitnessPointHomeomorph x ≫ compactWitnessSchemeInclusion).left cp) = _
    exact congrArg (fun f => f.left cp) h
  change d (schemeComplexPoints.underlying (compactWitnessPointHomeomorph x)) ∉ witnessCompactPoints ↔
    x ∉ compactWitnessPoints
  rw [hUnder]
  suffices h : a.left cp ∈ witnessCompactPoints ↔ x ∈ compactWitnessPoints by exact not_congr h
  constructor
  · rintro ⟨i,hi⟩
    let c := compactAmbientPointHomeomorph (compactWitnessAmbientSingularPoint i)
    have hA := witnessCompactCenter_specPoint_eq i a.left
      (by rw [cubicAmbient_structure_eq]; exact a.w) hi.symm
    have hC := witnessCompactCenter_specPoint_eq i c.left
      (by rw [cubicAmbient_structure_eq]; exact c.w) (witnessCompactCenter_analytic_underlying i)
    have he : a = c := Over.OverMorphism.ext (hA.trans hC.symm)
    have hx := witnessInclusion_injective (compactAmbientPointHomeomorph.injective he)
    change x = compactWitnessSingularPoint i at hx
    rw [hx]
    fin_cases i <;> simp [compactWitnessPoints,compactWitnessSingularPoint]
  · intro hx
    have hEq : x = compactWitnessPoint0 ∨ x = compactWitnessPoint1 := by
      simpa [compactWitnessPoints] using hx
    have h (i : Fin 2) (hx' : x = compactWitnessSingularPoint i) : a.left cp ∈ witnessCompactPoints := by
      refine ⟨i,?_⟩
      change witnessFiniteAffineEmbedding (witnessFinitePoint i) =
        (compactAmbientPointHomeomorph (witnessInclusion x)).left cp
      rw [hx']
      exact (witnessCompactCenter_analytic_underlying i).symm
    exact hEq.elim (h 0) (h 1)

/-- The native points of the regular algebraic open are the literal
complement of the marked singular points in the compact witness. -/
def witnessOriginalRegularPointHomeomorph : compactWitnessRegularOpen ≃ₜ
    schemeComplexPoints witnessOriginalRegularOver := by
  let P := compactWitnessPointHomeomorph
  let V : Set (schemeComplexPoints compactWitnessSchemeOver) :=
    schemeComplexPoints.underlying ⁻¹' Set.range j.left
  have hV : P ⁻¹' V = (compactWitnessRegularOpen : Set CompactWitness) := by
    ext x
    change schemeComplexPoints.underlying (P x) ∈ Set.range O.ι ↔ _
    rw [← Scheme.Hom.coe_opensRange, O.opensRange_ι]
    exact nativePoint_avoids_centers_iff x
  let h := schemeComplexPoints.openImmersionPointHomeomorph j
  let E : ↥(P ⁻¹' V) ≃ₜ ↥V := {
    toFun x := ⟨P x.val,x.property⟩
    invFun x := ⟨P.symm x.val, by change P (P.symm x.val) ∈ V; rw [P.apply_symm_apply]; exact x.property⟩
    left_inv x := Subtype.ext (P.symm_apply_apply x.val)
    right_inv x := Subtype.ext (P.apply_symm_apply x.val)
    continuous_toFun := (P.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (P.symm.continuous.comp continuous_subtype_val).subtype_mk
      (fun x => by change P (P.symm x.val) ∈ V; rw [P.apply_symm_apply]; exact x.property) }
  exact (Homeomorph.setCongr hV.symm).trans (E.trans h.symm)

theorem witnessOriginalRegularPointHomeomorph_toCompact (x : compactWitnessRegularOpen) :
    schemeComplexPoints.map witnessOriginalRegularInclusion (witnessOriginalRegularPointHomeomorph x) =
      compactWitnessPointHomeomorph x.val := by
  let h := schemeComplexPoints.openImmersionPointHomeomorph j
  change schemeComplexPoints.map j (h.symm ⟨compactWitnessPointHomeomorph x.val,_⟩) =
    compactWitnessPointHomeomorph x.val
  rw [← schemeComplexPoints.openImmersionPointHomeomorph_val j, h.apply_symm_apply]

#print axioms witnessOriginalRegularPointHomeomorph
#print axioms witnessOriginalRegularPointHomeomorph_toCompact

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
