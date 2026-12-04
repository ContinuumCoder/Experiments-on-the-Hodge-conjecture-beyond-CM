import MumfordUpstream.CubicMovingRegularScheme

/-! The open immersion into the actual smooth cubic intertwines the
geometric covering signs, before taking ordinary Betti pullback. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAlgebraicAmbient
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable (q : CubicPlaneParameter) (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
  range (movingSectionAmbientPoint q.rows q.2))

theorem movingCubicRegularPointHomeomorph_inclusion (x : cubicFamilyOpen q) :
    movingCubicRegularPointHomeomorph q hJ x ≫ movingCubicRegularInclusion q hJ =
      movingCubicPointHomeomorph (coefficients q.rows q.2) x.val := by
  let j := movingCubicRegularInclusion q hJ
  let E := schemeComplexPoints.openImmersionPointHomeomorph j
  let y : ↥(schemeComplexPoints.underlying ⁻¹' range j.left : Set (schemeComplexPoints (cubicFamilyAlgebraicOver
      (coefficients q.rows q.2)))) := ⟨movingCubicPointHomeomorph (coefficients q.rows q.2) x.val,
    show schemeComplexPoints.underlying (movingCubicPointHomeomorph (coefficients q.rows q.2) x.val) ∈ range j.left from by
      change _ ∈ range (movingCubicRegularOpen q hJ).ι
      rw [← Scheme.Hom.coe_opensRange, (movingCubicRegularOpen q hJ).opensRange_ι]
      exact (movingCubicRegularOpen_mem_iff q hJ x.val).mpr x.property⟩
  change (E (E.symm y)).val = y.val
  rw [E.apply_symm_apply]

def movingCubicRegularSignHomeomorph : schemeComplexPoints (movingCubicRegularOver q hJ) ≃ₜ
    schemeComplexPoints (movingCubicRegularOver q hJ) :=
  (movingCubicRegularPointHomeomorph q hJ).symm.trans
    ((cubicFamilyOpenInvolution q).trans (movingCubicRegularPointHomeomorph q hJ))

theorem movingCubicRegularSignHomeomorph_inclusion (x : schemeComplexPoints (movingCubicRegularOver q hJ)) :
    movingCubicRegularSignHomeomorph q hJ x ≫ movingCubicRegularInclusion q hJ =
      (x ≫ movingCubicRegularInclusion q hJ) ≫ movingCubicAlgebraicSign (coefficients q.rows q.2) := by
  let E := movingCubicRegularPointHomeomorph q hJ
  let y := E.symm x
  let j := movingCubicRegularInclusion q hJ
  let s := movingCubicAlgebraicSign (coefficients q.rows q.2)
  change E (cubicFamilyOpenInvolution q y) ≫ j = (x ≫ j) ≫ s
  have hy : x = E y := (E.apply_symm_apply x).symm
  calc
    _ = movingCubicPointHomeomorph (coefficients q.rows q.2) (cubicFamilyFibreInvolution q y.val) :=
      movingCubicRegularPointHomeomorph_inclusion q hJ (cubicFamilyOpenInvolution q y)
    _ = ((E y) ≫ j) ≫ s := by
      rw [movingCubicRegularPointHomeomorph_inclusion]
      exact movingCubicPointHomeomorph_equivariant _ _
    _ = _ := congrArg (fun z => (z ≫ j) ≫ s) hy.symm

/-- A map to the actual regular open is equivariant once its composite
with the compact inclusion intertwines the covering signs. -/
theorem movingRegularPointSign_of_compact {T : Over (Spec (.of ℂ))}
    (k : T ⟶ movingCubicRegularOver q hJ) (x y : schemeComplexPoints T)
    (h : y ≫ k ≫ movingCubicRegularInclusion q hJ =
      (x ≫ k ≫ movingCubicRegularInclusion q hJ) ≫ movingCubicAlgebraicSign (coefficients q.rows q.2)) :
    y ≫ k = movingCubicRegularSignHomeomorph q hJ (x ≫ k) := by
  let j := movingCubicRegularInclusion q hJ
  apply (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).injective
  change (y ≫ k) ≫ j = movingCubicRegularSignHomeomorph q hJ (x ≫ k) ≫ j
  rw [movingCubicRegularSignHomeomorph_inclusion]
  simpa only [Category.assoc] using h

#print axioms movingRegularPointSign_of_compact

end
end MumfordUpstream.CubicAmbientTopology
