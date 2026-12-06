import MumfordUpstream.AnalyticOpenModuleRestriction

/-! On a cartesian square of open immersions of complex schemes, the
literal complement chart and its image determine the same analytic open. -/

namespace MumfordUpstream.AnalyticOpenComplementChart

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.AnalyticOpenModuleRestriction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev T (Z : Over complexBase) := schemeComplexPoints Z
private abbrev P {Z Y : Over complexBase} (j : Z ⟶ Y) := schemeComplexPoints.map j
private abbrev preimageOpen {Z Y : Over complexBase} (j : Z ⟶ Y) :=
  Opens.map (schemeComplexPointsFunctor.map j)

/-- Membership in the range of the actual analytic open immersion can
be checked in the underlying scheme. -/
theorem mem_analyticOpenRange_iff {U X : Over complexBase} (j : U ⟶ X)
    [IsOpenImmersion j.left] (x : T X) :
    x ∈ Set.range (P j) ↔ schemeComplexPoints.underlying x ∈ Set.range j.left := by
  let e := schemeComplexPoints.openImmersionPointHomeomorph j
  constructor
  · rintro ⟨z,rfl⟩
    change (schemeComplexPoints.map j z).underlying ∈ Set.range j.left
    rw [← schemeComplexPoints.openImmersionPointHomeomorph_val j]
    exact (e z).property
  · intro hx
    refine ⟨e.symm ⟨x,hx⟩,?_⟩
    change schemeComplexPoints.map j (e.symm ⟨x,hx⟩) = x
    rw [← schemeComplexPoints.openImmersionPointHomeomorph_val j]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)

variable {Y V Z W : Over complexBase}
  (j : V ⟶ Y) (j' : W ⟶ Z) (f : Z ⟶ Y) (u : W ⟶ V)
  [IsOpenImmersion j.left] [IsOpenImmersion j'.left] [IsOpenImmersion f.left]
  [IsOpenImmersion u.left]
  (hcomm : u ≫ j = j' ≫ f) (hRange : Set.range j'.left = f.left ⁻¹' Set.range j.left)

include hcomm hRange in
theorem analyticOpenComplementChart_image (B : Opens (T Z)) :
    (openImageFunctor u).obj ((preimageOpen j').obj B) =
      (preimageOpen j).obj ((openImageFunctor f).obj B) := by
  ext x
  change (∃ w : T W, P j' w ∈ B ∧ P u w = x) ↔
    ∃ z : T Z, z ∈ B ∧ P f z = P j x
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨P j' w,hw,?_⟩
    exact (congrArg (fun k : W ⟶ Y => P k w) hcomm).symm
  · rintro ⟨z,hz,he⟩
    have hzJ : P f z ∈ Set.range (P j) := ⟨x,he.symm⟩
    have hZ : schemeComplexPoints.underlying z ∈ Set.range j'.left := by
      rw [hRange]
      change f.left (schemeComplexPoints.underlying z) ∈ Set.range j.left
      exact (mem_analyticOpenRange_iff j (P f z)).mp hzJ
    obtain ⟨w,hw⟩ := (mem_analyticOpenRange_iff j' z).mpr hZ
    refine ⟨w,hw.symm ▸ hz,?_⟩
    apply (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).injective
    exact (congrArg (fun k : W ⟶ Y => P k w) hcomm).trans ((congrArg (P f) hw).trans he)

#print axioms mem_analyticOpenRange_iff
#print axioms analyticOpenComplementChart_image

end
end MumfordUpstream.AnalyticOpenComplementChart

