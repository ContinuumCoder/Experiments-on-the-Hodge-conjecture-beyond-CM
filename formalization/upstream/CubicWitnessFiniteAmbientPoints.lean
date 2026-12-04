import MumfordUpstream.CubicWitnessFiniteAffineAmbient
import MumfordUpstream.CubicCompactAffineComplexPoints

/-! The finite affine ambient scheme for the chosen witness has the same
complex-point topology and divisor inclusion as the finite analytic chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicCompactAffineChart
open CubicAmbientTopology CubicRelativePurity
open CubicAlgebraicAnalyticEquations (witnessCoefficients scaledFiniteWitness)
open Mumford.Cubic.Toric Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- The relabeling from the five chart coordinates to the iterated
polynomial ring used for the projective dehomogenization. -/
def witnessFiniteAmbientAffineIso :
    affineSchemeOver ℂ NewtonAmbientRing ≅ affineSchemeOver ℂ FibreChartPolynomial :=
  Over.isoMk (Scheme.Spec.mapIso witnessAffinePolynomialEquiv.symm.toRingEquiv.toCommRingCatIso.op) (by
    change Spec.map (CommRingCat.ofHom witnessAffinePolynomialEquiv.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ FibreChartPolynomial)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact witnessAffinePolynomialEquiv.symm.commutes)

theorem witnessFiniteAmbientAffineIso_embedding :
    (witnessFiniteAmbientAffineIso.hom ≫ compactCubicAmbientOpenOver false).left =
      witnessFiniteAffineEmbedding := by
  simp only [Over.comp_left]
  change Spec.map witnessAffinePolynomialEquiv.toRingEquiv.toCommRingCatIso.inv ≫
    compactCubicAmbientOpenAt false = _
  simp only [compactCubicAmbientOpenAt, witnessFiniteAffineEmbedding, Proj.awayι, Category.assoc]
  rfl

def witnessFiniteAmbientOpenOver :
    affineSchemeOver ℂ NewtonAmbientRing ⟶ compactCubicAmbientOver :=
  witnessFiniteAmbientAffineIso.hom ≫ compactCubicAmbientOpenOver false

private theorem witnessFiniteAmbientOpenOver_points_isOpenEmbedding :
    Topology.IsOpenEmbedding (schemeComplexPoints.map witnessFiniteAmbientOpenOver) := by
  have : IsOpenImmersion witnessFiniteAmbientOpenOver.left := by
    change IsOpenImmersion witnessFiniteAffineEmbedding
    infer_instance
  exact schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion _

private def witnessAffinePointsIso :
    schemeComplexPoints (affineSchemeOver ℂ NewtonAmbientRing) ≃ₜ
      schemeComplexPoints (affineSchemeOver ℂ FibreChartPolynomial) where
  toFun := schemeComplexPoints.map witnessFiniteAmbientAffineIso.hom
  invFun := schemeComplexPoints.map witnessFiniteAmbientAffineIso.inv
  left_inv x := by rw [← schemeComplexPoints.map_comp, Iso.hom_inv_id, schemeComplexPoints.map_id]
  right_inv x := by rw [← schemeComplexPoints.map_comp, Iso.inv_hom_id, schemeComplexPoints.map_id]
  continuous_toFun := schemeComplexPoints.continuous_map _
  continuous_invFun := schemeComplexPoints.continuous_map _

/-- Complex points of the witness affine ambient chart are the finite
analytic patch with homogeneous fiber coordinate (e=1). -/
def witnessFiniteAmbientAnalyticPatch :
    schemeComplexPoints (affineSchemeOver ℂ NewtonAmbientRing) ≃ₜ
      Set.range (projectivePatchMap false (0 : Fin 5)) :=
  witnessAffinePointsIso.trans (compactCubicAmbientAnalyticPatch false)

def witnessFiniteAmbientEvaluation (v : Fin 5 → ℂ) :
    schemeComplexPoints (affineSchemeOver ℂ NewtonAmbientRing) :=
  affineSchemePointHomeomorph NewtonAmbientRing (MvPolynomial.aeval v)

theorem witnessFiniteAmbientAnalyticPatch_eval (v : Fin 5 → ℂ) :
    (witnessFiniteAmbientAnalyticPatch (witnessFiniteAmbientEvaluation v)).val =
      projectivePatchMap false (0 : Fin 5) (witnessToFinitePatch v) := by
  let e := witnessAffinePolynomialEquiv
  let χ : affineComplexPoints NewtonAmbientRing := MvPolynomial.aeval v
  have hIso : witnessFiniteAmbientAffineIso.hom =
      affineAlgHomOverSpecEquiv ℂ FibreChartPolynomial NewtonAmbientRing e.symm.toAlgHom := by
    apply Over.OverMorphism.ext
    rfl
  change (compactCubicAmbientAnalyticPatch false
    (affineSchemePointEquiv NewtonAmbientRing χ ≫ witnessFiniteAmbientAffineIso.hom)).val = _
  rw [hIso, ← affineSchemePointEquiv_comap]
  apply compactCubicAmbientAnalyticPatch_orderedCoordinates
  · change χ (e.symm (MvPolynomial.C Polynomial.X)) = v 0
    have h : e (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X := by
      simp [e, witnessAffinePolynomialEquiv, witnessAffineIndex]
    rw [← h, AlgEquiv.symm_apply_apply]
    exact MvPolynomial.aeval_X _ _
  · intro j
    change χ (e.symm (MvPolynomial.X j)) = v j.val
    have h : e (MvPolynomial.X j.val) = MvPolynomial.X j := by
      obtain ⟨i, hi⟩ := j
      simp [e, witnessAffinePolynomialEquiv, witnessAffineIndex, hi]
    rw [← h, AlgEquiv.symm_apply_apply]
    exact MvPolynomial.aeval_X _ _

/-- In the witness patch the analytic cubic equation and the original
embedded compact witness have the same zero locus. -/
theorem witnessFiniteAmbientAnalyticPatch_mem_witness
    (x : schemeComplexPoints (affineSchemeOver ℂ NewtonAmbientRing)) :
    (witnessFiniteAmbientAnalyticPatch x).val ∈ cubicAnalyticLocus witnessCoefficients ↔
      (witnessFiniteAmbientAnalyticPatch x).val ∈ Set.range witnessInclusion := by
  obtain ⟨χ, rfl⟩ := (affineSchemePointHomeomorph NewtonAmbientRing).surjective x
  let v : Fin 5 → ℂ := fun i => χ (MvPolynomial.X i)
  have hχ : χ = MvPolynomial.aeval v := by
    apply MvPolynomial.algHom_ext
    intro i
    change χ (MvPolynomial.X i) = MvPolynomial.aeval v (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X]
  rw [hχ]
  change (witnessFiniteAmbientAnalyticPatch (witnessFiniteAmbientEvaluation v)).val ∈ _ ↔
    (witnessFiniteAmbientAnalyticPatch (witnessFiniteAmbientEvaluation v)).val ∈ _
  rw [witnessFiniteAmbientAnalyticPatch_eval, projectivePatchMap_mem_iff,
    projectivePatchMap_mem_cubicAnalyticLocus_iff]
  have hA : eval (Mumford.Cubic.dehomogenizedLift 0 (witnessToFinitePatch v))
      (cubicAnalyticChartPolynomial witnessCoefficients false) =
        finiteEquation witnessCoefficients (v 0) 1 (v 1) (v 2) (v 3) (v 4) := by
    simpa only [cubicAnalyticEquation, finiteEChart, witnessAffineToAmbientModel,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply] using
      cubicAnalyticEquation_on_finiteEChart witnessCoefficients v
  have hW : eval (Mumford.Cubic.dehomogenizedLift 0 (witnessToFinitePatch v)) (chartPolynomial false) =
      Mumford.Cubic.witnessAffineEquation v := by
    simpa only [ambientDefiningFunction, finiteEChart, witnessAffineToAmbientModel,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply] using
      ambientDefiningFunction_on_witnessAffine v
  rw [hA, hW]
  change _ = 0 ↔ Mumford.Cubic.scaledCubicEquation (v 0) 1 (v 1) (v 2) (v 3) (v 4) = 0
  rw [scaledFiniteWitness, mul_eq_zero]
  exact (or_iff_right (by norm_num : (150 : ℂ) ≠ 0)).symm

/-- Identify the open image in the actual compact ambient complex points
with the finite open image in the paper's analytic ambient space. -/
def witnessFiniteAmbientOpenAnalyticPatch :
    Set.range (schemeComplexPoints.map witnessFiniteAmbientOpenOver) ≃ₜ
      Set.range (projectivePatchMap false (0 : Fin 5)) :=
  witnessFiniteAmbientOpenOver_points_isOpenEmbedding.isEmbedding.toHomeomorph.symm.trans
    witnessFiniteAmbientAnalyticPatch

def witnessFiniteAffineDivisorInclusion (A : CubicCoefficients ℂ) :
    affineSchemeOver ℂ (CompactAffineRingAt A false) ⟶ affineSchemeOver ℂ NewtonAmbientRing :=
  compactCubicAffineToAmbient A false ≫ witnessFiniteAmbientAffineIso.inv

/-- The inclusion into the original compact ambient scheme factors through
the exact witness affine chart used for the toric modification. -/
theorem witnessFiniteAffineDivisorInclusion_embedding (A : CubicCoefficients ℂ) :
    (witnessFiniteAffineDivisorInclusion A).left ≫ witnessFiniteAffineEmbedding =
      compactCubicAffineOpenAt A false ≫ cubicDivisorToAmbient A := by
  rw [← witnessFiniteAmbientAffineIso_embedding, ← Over.comp_left]
  unfold witnessFiniteAffineDivisorInclusion
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Over.comp_left]
  change (compactCubicAffineToAmbient A false).left ≫ compactCubicAmbientOpenAt false = _
  exact (compactCubicAffineOpenAt_toAmbient A false).symm

/-- The finite affine divisor chart is the restriction of the compact
divisor along the original affine embedding. -/
theorem witnessFiniteAffineDivisorInclusion_isPullback (A : CubicCoefficients ℂ) :
    IsPullback (witnessFiniteAffineDivisorInclusion A).left (compactCubicAffineOpenAt A false)
      witnessFiniteAffineEmbedding (cubicDivisorToAmbient A) := by
  let : IsOpenImmersion (compactCubicAmbientOpenAt false) := compactCubicAmbientOpenAt_isOpenImmersion false
  let : IsIso witnessFiniteAmbientAffineIso.hom.left :=
    inferInstanceAs (IsIso ((Over.forget (Spec (.of ℂ))).map witnessFiniteAmbientAffineIso.hom))
  have hA : witnessFiniteAffineEmbedding.opensRange = (compactCubicAmbientOpenAt false).opensRange := by
    apply TopologicalSpace.Opens.ext
    change Set.range witnessFiniteAffineEmbedding = Set.range (compactCubicAmbientOpenAt false)
    rw [← witnessFiniteAmbientAffineIso_embedding, Over.comp_left]
    exact congrArg (fun U : cubicAmbientScheme.Opens => (U : Set cubicAmbientScheme))
      (Scheme.Hom.opensRange_comp_of_isIso witnessFiniteAmbientAffineIso.hom.left (compactCubicAmbientOpenAt false))
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (compactCubicAffineOpenAt_ambient_isPullback A false) (⊤ : (Spec (.of FibreChartPolynomial)).Opens)
  apply IsOpenImmersion.isPullback _ _ _ _ (witnessFiniteAffineDivisorInclusion_embedding A).symm
  rw [hA]
  simpa only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange] using h.symm

theorem witnessFiniteAmbientAnalyticPatch_divisor (A : CubicCoefficients ℂ)
    (z : schemeComplexPoints (affineSchemeOver ℂ (CompactAffineRingAt A false))) :
    witnessFiniteAmbientAnalyticPatch (schemeComplexPoints.map (witnessFiniteAffineDivisorInclusion A) z) =
      (compactCubicAffineAnalyticPatchAt A false z).val := by
  change compactCubicAmbientAnalyticPatch false (schemeComplexPoints.map witnessFiniteAmbientAffineIso.hom
    (schemeComplexPoints.map (witnessFiniteAffineDivisorInclusion A) z)) = _
  rw [← schemeComplexPoints.map_comp, witnessFiniteAffineDivisorInclusion, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact compactCubicAffineAnalyticPatch_toAmbient A false z

theorem witnessFiniteAffineDivisorInclusion_range
    (x : schemeComplexPoints (affineSchemeOver ℂ NewtonAmbientRing)) :
    x ∈ Set.range (schemeComplexPoints.map (witnessFiniteAffineDivisorInclusion witnessCoefficients)) ↔
      (witnessFiniteAmbientAnalyticPatch x).val ∈ Set.range witnessInclusion := by
  rw [← witnessFiniteAmbientAnalyticPatch_mem_witness]
  constructor
  · rintro ⟨z, rfl⟩
    rw [witnessFiniteAmbientAnalyticPatch_divisor]
    exact (compactCubicAffineAnalyticPatchAt witnessCoefficients false z).property
  · intro hx
    let y := compactCubicAffineAnalyticPatchAt witnessCoefficients false
    let z := y.symm ⟨witnessFiniteAmbientAnalyticPatch x, hx⟩
    refine ⟨z, witnessFiniteAmbientAnalyticPatch.injective ?_⟩
    rw [witnessFiniteAmbientAnalyticPatch_divisor]
    exact congrArg Subtype.val (y.apply_symm_apply ⟨witnessFiniteAmbientAnalyticPatch x, hx⟩)

#print axioms witnessFiniteAmbientAffineIso_embedding
#print axioms witnessFiniteAmbientOpenAnalyticPatch
#print axioms witnessFiniteAmbientAnalyticPatch_eval
#print axioms witnessFiniteAffineDivisorInclusion_range
#print axioms witnessFiniteAffineDivisorInclusion_embedding
#print axioms witnessFiniteAffineDivisorInclusion_isPullback
#print axioms witnessFiniteAmbientAnalyticPatch_divisor

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
