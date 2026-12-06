import MumfordUpstream.CubicWitnessCompactAnalyticDivisor
import MumfordUpstream.CubicAmbientAnalyticAtlas
import MumfordUpstream.CubicAmbientIntegral
import MumfordUpstream.CubicWitnessCommonComplexBase
import MumfordUpstream.CubicWitnessModificationSmooth

/-! The complement in the original projective scheme is the actual
open complement of the analytic cubic witness. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAmbientTopology CubicWitnessFiniteAffineAmbient CubicAlgebraicFormsModel
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

def witnessOriginalAlgebraicComplement : cubicAmbientScheme.Opens :=
  ⟨(Set.range compactWitnessSchemeInclusion.left)ᶜ,
    compactWitnessSchemeInclusion.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem witnessOriginalAlgebraicComplement_disjoint (x : compactWitnessSchemeOver.left) :
    compactWitnessSchemeInclusion.left x ∉ witnessOriginalAlgebraicComplement := by
  exact fun h => h ⟨x,rfl⟩

def witnessOriginalComplementOver :=
  Over.mk (witnessOriginalAlgebraicComplement.ι ≫ compactAmbientSchemeOver.hom)

def witnessOriginalComplementInclusion : witnessOriginalComplementOver ⟶ compactAmbientSchemeOver :=
  Over.homMk witnessOriginalAlgebraicComplement.ι rfl

instance witnessOriginalComplementInclusion_open : IsOpenImmersion witnessOriginalComplementInclusion.left :=
  inferInstanceAs (IsOpenImmersion witnessOriginalAlgebraicComplement.ι)

private theorem witnessOriginalComplement_coordinates (x : ambientTop) :
    x ∈ ambientComplement ↔
      schemeComplexPoints.underlying (compactAmbientPointHomeomorph x) ∈
        Set.range witnessOriginalComplementInclusion.left := by
  have h := compactAmbientPointHomeomorph_mem_witness x
  rw [schemeComplexPoints_range_closedImmersion] at h
  have hRange : Set.range witnessOriginalComplementInclusion.left =
      (witnessOriginalAlgebraicComplement : Set cubicAmbientScheme) := by
    change Set.range witnessOriginalAlgebraicComplement.ι = _
    rw [← Scheme.Hom.coe_opensRange,witnessOriginalAlgebraicComplement.opensRange_ι]
  rw [hRange]
  exact not_congr h.symm

/-- Comparison on the actual open immersions used by the pole complexes. -/
def witnessOriginalComplementHomeomorph :
    ambientComplement ≃ₜ schemeComplexPoints witnessOriginalComplementOver :=
  (compactAmbientPointHomeomorph.subtype witnessOriginalComplement_coordinates).trans
    (schemeComplexPoints.openImmersionPointHomeomorph witnessOriginalComplementInclusion).symm

theorem witnessOriginalComplementHomeomorph_inclusion (x : ambientComplement) :
    schemeComplexPoints.map witnessOriginalComplementInclusion (witnessOriginalComplementHomeomorph x) =
      compactAmbientPointHomeomorph x.val := by
  let e := schemeComplexPoints.openImmersionPointHomeomorph witnessOriginalComplementInclusion
  exact congrArg Subtype.val (e.apply_symm_apply
    ⟨compactAmbientPointHomeomorph x.val,(witnessOriginalComplement_coordinates x.val).mp x.property⟩)

instance witnessOriginalAlgebraicComplement_nonempty : Nonempty witnessOriginalAlgebraicComplement := by
  obtain ⟨x,_,hx⟩ := ambientComplement_dense.inter_open_nonempty Set.univ isOpen_univ
    ⟨ambientChartParametrization (false,4) (fun _ => 1),Set.mem_univ _⟩
  have h := (witnessOriginalComplement_coordinates x).mp hx
  obtain ⟨y,hy⟩ := h
  exact ⟨y⟩

instance witnessOriginalComplementOver_integral : IsIntegral witnessOriginalComplementOver.left := by
  change IsIntegral witnessOriginalAlgebraicComplement.toScheme
  exact isIntegral_of_isOpenImmersion witnessOriginalAlgebraicComplement.ι

instance witnessOriginalComplementOver_smooth : Smooth witnessOriginalComplementOver.hom := by
  change Smooth (witnessOriginalAlgebraicComplement.ι ≫ compactAmbientSchemeOver.hom)
  have h : compactAmbientSchemeOver.hom = cubicAmbientToComplex := cubicAmbient_structure_eq.symm
  rw [h]
  let : Smooth cubicAmbientToComplex := cubicAmbientToComplex_smooth
  infer_instance

#print axioms witnessOriginalComplementHomeomorph_inclusion
#print axioms witnessOriginalComplementOver_integral
#print axioms witnessOriginalComplementOver_smooth

end
end MumfordUpstream.CubicAlgebraicAmbient
