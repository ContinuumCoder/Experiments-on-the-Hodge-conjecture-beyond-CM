import MumfordUpstream.CubicCompactAffineChart
import MumfordUpstream.CubicAlgebraicProper
import MumfordUpstream.CubicAmbientSingularCoordinates
import MumfordUpstream.CubicProjectiveRegularChart
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.PresentationPointTopology
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.OpenImmersion

/-! The compact cubic scheme has the indicated ordinary affine
zero loci over both base charts. -/

namespace MumfordUpstream.CubicCompactAffineChart

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicEquations
open CubicRelativePurity CubicProjectiveTopology CubicAmbientTopology
open Mumford.CubicDivisorTransition
open Mumford.Cubic (ProjectivePatchIndex dehomogenizedLift)
open CubicAlgebraicAnalyticEquations (witnessCoefficients scaledFiniteWitness)
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.PresentationPointTopology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.PolynomialEvaluation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.SheafCohomology.Projective.SpaceChart.MvPolynomial

noncomputable section

set_option maxHeartbeats 425000

abbrev CompactAffineIndex := Option FibreIndex

private abbrev P := MvPolynomial CompactAffineIndex ℂ
private abbrev D := FibreChartPolynomial
private abbrev e : P ≃ₐ[ℂ] D := MvPolynomial.optionEquivRight ℂ FibreIndex
private abbrev I (A : CubicCoefficients ℂ) (b : Bool) := Ideal.span {compactAffineEquationAt A b}

private def relation (A : CubicCoefficients ℂ) (b : Bool) : Unit → P :=
  fun _ => e.symm (compactAffineEquationAt A b)

private def affinePresentation (A : CubicCoefficients ℂ) (b : Bool) :
    (P ⧸ Ideal.span (Set.range (relation A b))) ≃ₐ[ℂ] CompactAffineRingAt A b :=
  Ideal.quotientEquivAlg (Ideal.span (Set.range (relation A b))) (I A b) e (by
    have h : Set.range (relation A b) = {e.symm (compactAffineEquationAt A b)} := by
      ext x
      simp [relation, eq_comm]
    rw [h, Ideal.map_span, Set.image_singleton]
    change Ideal.span {compactAffineEquationAt A b} = Ideal.span {e (e.symm (compactAffineEquationAt A b))}
    rw [AlgEquiv.apply_symm_apply])

private abbrev coord (z : CompactAffineIndex → ℂ) (i : Fin 5) (hi : i ≠ 0) :=
  z (some ⟨i, hi⟩)

/-- The analytic equation on the fiber chart at (e=1)
over either base chart. -/
def compactCubicAnalyticEquationAt (A : CubicCoefficients ℂ) (b : Bool) (z : CompactAffineIndex → ℂ) : ℂ :=
  cubicHomogeneousEquation A b (z none) (fun i => if hi : i = 0 then 1 else coord z i hi)

abbrev compactCubicAnalyticEquation (A : CubicCoefficients ℂ) := compactCubicAnalyticEquationAt A true

private def evaluate (z : CompactAffineIndex → ℂ) : D →+* ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.evalRingHom (z none)) (fun i => z (some i))

private theorem evaluation_comp (z : CompactAffineIndex → ℂ) :
    (evaluate z).comp e.toRingHom = MvPolynomial.eval z := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change evaluate z (e (MvPolynomial.C a)) = MvPolynomial.eval z (MvPolynomial.C a)
    rw [MvPolynomial.optionEquivRight_C]
    simp [evaluate]
  · rintro (_ | j)
    · change evaluate z (e (MvPolynomial.X none)) = MvPolynomial.eval z (MvPolynomial.X none)
      rw [MvPolynomial.optionEquivRight_X_none]
      simp [evaluate]
    · change evaluate z (e (MvPolynomial.X (some j))) = MvPolynomial.eval z (MvPolynomial.X (some j))
      rw [MvPolynomial.optionEquivRight_X_some]
      simp [evaluate]

private theorem evaluation_equation (A : CubicCoefficients ℂ) (b : Bool) (z : CompactAffineIndex → ℂ) :
    evaluate z (compactAffineEquationAt A b) = compactCubicAnalyticEquationAt A b z := by
  let q := (evaluate z).comp (dehomogenizeAux chartBase (0 : Fin 5))
  let i : ℂ →+* MvPolynomial (Fin 5) chartBase := MvPolynomial.C.comp Polynomial.C
  have hA : (A.map i).map q = A := by
    simp [CubicCoefficients.map, LinearCoefficients.map, i, q, evaluate]
  cases b
  · change q (finiteEquation (A.map i) (MvPolynomial.C Polynomial.X) (MvPolynomial.X 0)
      (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4)) = _
    rw [map_finiteEquation, hA]
    simp [compactCubicAnalyticEquationAt, cubicHomogeneousEquation, q, evaluate, coord, dehomogenizeAux_X_ne,
      show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide]
  · change q (infinityEquation (A.map i) (MvPolynomial.C Polynomial.X) (MvPolynomial.X 0)
      (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4)) = _
    rw [map_infinityEquation, hA]
    simp [compactCubicAnalyticEquationAt, cubicHomogeneousEquation, q, evaluate, coord, dehomogenizeAux_X_ne,
      show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide]

private theorem relation_evaluate (A : CubicCoefficients ℂ) (b : Bool) (z : CompactAffineIndex → ℂ) :
    MvPolynomial.eval z (relation A b ()) = compactCubicAnalyticEquationAt A b z := by
  rw [← evaluation_comp z]
  change evaluate z (e (e.symm (compactAffineEquationAt A b))) = _
  rw [AlgEquiv.apply_symm_apply, evaluation_equation]

/-- The native complex points of the chart of the actual compact
cubic are homeomorphic to its analytic equation locus. -/
def compactCubicAffineComplexPointsAt (A : CubicCoefficients ℂ) (b : Bool) :
    schemeComplexPoints (affineSchemeOver ℂ (CompactAffineRingAt A b)) ≃ₜ
      {z : CompactAffineIndex → ℂ // compactCubicAnalyticEquationAt A b z = 0} := by
  have h : ({z | ∀ j : Unit, MvPolynomial.eval z (relation A b j) = 0} : Set (CompactAffineIndex → ℂ)) =
      {z | compactCubicAnalyticEquationAt A b z = 0} := by
    ext z
    change (∀ j : Unit, MvPolynomial.eval z (relation A b j) = 0) ↔ compactCubicAnalyticEquationAt A b z = 0
    constructor
    · intro hz
      exact (relation_evaluate A b z).symm.trans (hz ())
    · intro hz j
      cases j
      exact (relation_evaluate A b z).trans hz
  exact (affineSchemePointHomeomorph (CompactAffineRingAt A b)).symm.trans
    ((affineComplexPoints.comapHomeomorph (affinePresentation A b)).trans
      ((equationsComplexPointsHomeomorph (relation A b)).trans (Homeomorph.setCongr h)))

abbrev compactCubicAffineComplexPoints (A : CubicCoefficients ℂ) := compactCubicAffineComplexPointsAt A true

private def patchCoordinates :
    (CompactAffineIndex → ℂ) ≃ₜ (ProjectivePatchIndex (0 : Fin 5) → ℂ) where
  toFun z y :=
    Fin.cases (fun _ => z none) (fun i hi => z (some ⟨i, fun h => hi (congrArg Fin.succ h)⟩)) y.val y.property
  invFun z :=
    fun i => i.elim (z (baseCoord (0 : Fin 5)))
      (fun j => z ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩)
  left_inv z := by
    funext i
    cases i <;> rfl
  right_inv z := by
    funext i
    obtain ⟨i, hi⟩ := i
    refine Fin.cases ?_ (fun j => ?_) i hi <;> intro h <;> rfl
  continuous_toFun := by
    apply continuous_pi
    rintro ⟨i, hi⟩
    refine Fin.cases ?_ (fun j => ?_) i hi <;> intro h
    · exact continuous_apply _
    · exact continuous_apply _
  continuous_invFun := by
    apply continuous_pi
    intro i
    cases i <;> exact continuous_apply _

private theorem patchCoordinates_equation (A : CubicCoefficients ℂ) (b : Bool) (z : CompactAffineIndex → ℂ) :
    projectivePatchMap b 0 (patchCoordinates z) ∈ cubicAnalyticLocus A ↔
      compactCubicAnalyticEquationAt A b z = 0 := by
  rw [projectivePatchMap_mem_cubicAnalyticLocus_iff]
  let y := (modelToPatch (0 : Fin 5)).symm (patchCoordinates z)
  have h := cubicAnalyticEquation_eq_homogeneous A b 0 y
  simp only [cubicAnalyticEquation, y, ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h]
  have hv : (fibreNormalized 0 (patchCoordinates z)).val =
      (fun i => if hi : i = 0 then 1 else coord z i hi) := by
    funext j
    fin_cases j <;> simp [patchCoordinates, fibreNormalized, dehomogenizedLift, coord]
  rw [hv]
  rfl

private def ambientPatchHomeomorph (b : Bool) :
    (CompactAffineIndex → ℂ) ≃ₜ Set.range (projectivePatchMap b (0 : Fin 5)) :=
  patchCoordinates.trans (projectivePatchMap_isOpenEmbedding b (0 : Fin 5)).isEmbedding.toHomeomorph

private def ambientCoordinates :
    schemeComplexPoints (affineSchemeOver ℂ FibreChartPolynomial) ≃ₜ (CompactAffineIndex → ℂ) :=
  (affineSchemePointHomeomorph D).symm.trans
    ((affineComplexPoints.comapHomeomorph e).trans (polynomialPointHomeomorph CompactAffineIndex))

/-- This is the same ambient patch used to embed the affine analytic cubic. -/
def compactCubicAmbientAnalyticPatch (b : Bool) :
    schemeComplexPoints (affineSchemeOver ℂ FibreChartPolynomial) ≃ₜ
      Set.range (projectivePatchMap b (0 : Fin 5)) :=
  ambientCoordinates.trans (ambientPatchHomeomorph b)

/-- The ambient homeomorphism evaluates the coordinates in the order
used by the analytic finite chart. -/
theorem compactCubicAmbientAnalyticPatch_orderedCoordinates (b : Bool)
    (χ : affineComplexPoints FibreChartPolynomial) (v : Fin 5 → ℂ)
    (hBase : χ (MvPolynomial.C Polynomial.X) = v 0)
    (hFibre : ∀ j : FibreIndex, χ (MvPolynomial.X j) = v j.val) :
    (compactCubicAmbientAnalyticPatch b (affineSchemePointHomeomorph D χ)).val =
      projectivePatchMap b (0 : Fin 5) (witnessToFinitePatch v) := by
  unfold compactCubicAmbientAnalyticPatch ambientCoordinates
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  change projectivePatchMap b 0 (patchCoordinates (fun i => χ (e (MvPolynomial.X i)))) = _
  apply congrArg (projectivePatchMap b (0 : Fin 5))
  have hCoordinates : (fun i => χ (e (MvPolynomial.X i))) =
      fun i => i.elim (v 0) (fun j => v j.val) := by
    funext i
    cases i
    · change χ (e (MvPolynomial.X none)) = v 0
      simpa only [e, MvPolynomial.optionEquivRight_X_none] using hBase
    · rename_i j
      change χ (e (MvPolynomial.X (some j))) = v j.val
      simpa only [e, MvPolynomial.optionEquivRight_X_some] using hFibre j
  rw [hCoordinates]
  funext i
  obtain ⟨i, hi⟩ := i
  fin_cases i <;> first | rfl | exact False.elim (hi rfl)

abbrev compactCubicAmbientOver :=
  Over.mk (CubicAlgebraicBaseProjection.cubicAmbientProjection ≫ OAI.PiExponent.ProjectiveLine.structureMap ℂ)

/-- The affine coordinates give the actual ambient open immersion over ℂ. -/
def compactCubicAmbientOpenOver (b : Bool) :
    affineSchemeOver ℂ FibreChartPolynomial ⟶ compactCubicAmbientOver :=
  Over.homMk (compactCubicAmbientOpenAt b) (compactCubicAmbientOpenAt_over b)

private theorem compactCubicAmbientOpenOver_points_isOpenEmbedding (b : Bool) :
    Topology.IsOpenEmbedding (schemeComplexPoints.map (compactCubicAmbientOpenOver b)) := by
  let : IsOpenImmersion (compactCubicAmbientOpenOver b).left := compactCubicAmbientOpenAt_isOpenImmersion b
  exact schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (compactCubicAmbientOpenOver b)

/-- The actual open subset of the compact ambient scheme's complex points has
the topology of the paper's corresponding analytic chart. -/
def compactCubicAmbientComplexPointsPatch (b : Bool) :
    Set.range (schemeComplexPoints.map (compactCubicAmbientOpenOver b)) ≃ₜ
      Set.range (projectivePatchMap b (0 : Fin 5)) :=
  (compactCubicAmbientOpenOver_points_isOpenEmbedding b).isEmbedding.toHomeomorph.symm.trans
    (compactCubicAmbientAnalyticPatch b)

private def solutionPatchHomeomorph (A : CubicCoefficients ℂ) (b : Bool) :
    {z : CompactAffineIndex → ℂ // compactCubicAnalyticEquationAt A b z = 0} ≃ₜ
      {w : Set.range (projectivePatchMap b (0 : Fin 5)) // w.val ∈ cubicAnalyticLocus A} where
  toFun z := ⟨ambientPatchHomeomorph b z.val, (patchCoordinates_equation A b z.val).mpr z.property⟩
  invFun w := ⟨(ambientPatchHomeomorph b).symm w.val, (patchCoordinates_equation A b _).mp (by
    change (ambientPatchHomeomorph b ((ambientPatchHomeomorph b).symm w.val)).val ∈ cubicAnalyticLocus A
    rw [(ambientPatchHomeomorph b).apply_symm_apply]
    exact w.property)⟩
  left_inv z := Subtype.ext ((ambientPatchHomeomorph b).symm_apply_apply z.val)
  right_inv z := Subtype.ext ((ambientPatchHomeomorph b).apply_symm_apply z.val)
  continuous_toFun := ((ambientPatchHomeomorph b).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((ambientPatchHomeomorph b).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The native algebraic affine chart and the corresponding open subset
of the paper's compact analytic cubic have the same ordinary topology. -/
def compactCubicAffineAnalyticPatchAt (A : CubicCoefficients ℂ) (b : Bool) :
    schemeComplexPoints (affineSchemeOver ℂ (CompactAffineRingAt A b)) ≃ₜ
      {w : Set.range (projectivePatchMap b (0 : Fin 5)) // w.val ∈ cubicAnalyticLocus A} :=
  (compactCubicAffineComplexPointsAt A b).trans (solutionPatchHomeomorph A b)

abbrev compactCubicAffineAnalyticPatch (A : CubicCoefficients ℂ) := compactCubicAffineAnalyticPatchAt A true

/-- The quotient map that cuts out the cubic in the ambient affine scheme. -/
def compactCubicAffineToAmbient (A : CubicCoefficients ℂ) (b : Bool) :
    affineSchemeOver ℂ (CompactAffineRingAt A b) ⟶ affineSchemeOver ℂ FibreChartPolynomial :=
  affineAlgHomOverSpecEquiv ℂ D (CompactAffineRingAt A b) (Ideal.Quotient.mkₐ ℂ (I A b))

/-- On ordinary complex points the algebraic quotient inclusion is the same
as the analytic inclusion of the cubic in the corresponding ambient patch. -/
theorem compactCubicAffineAnalyticPatch_toAmbient (A : CubicCoefficients ℂ) (b : Bool)
    (x : schemeComplexPoints (affineSchemeOver ℂ (CompactAffineRingAt A b))) :
    compactCubicAmbientAnalyticPatch b (schemeComplexPoints.map (compactCubicAffineToAmbient A b) x) =
      (compactCubicAffineAnalyticPatchAt A b x).val := by
  let q : D →ₐ[ℂ] CompactAffineRingAt A b := Ideal.Quotient.mkₐ ℂ (I A b)
  let hD := affineSchemePointHomeomorph D
  let hQ := affineSchemePointHomeomorph (CompactAffineRingAt A b)
  let χ := hQ.symm x
  have hMap : hD.symm (schemeComplexPoints.map (compactCubicAffineToAmbient A b) x) =
      affineComplexPoints.comap q χ := by
    apply hD.injective
    rw [hD.apply_symm_apply]
    change x ≫ compactCubicAffineToAmbient A b = affineSchemePointEquiv D (affineComplexPoints.comap q χ)
    rw [affineSchemePointEquiv_comap]
    exact congrArg (· ≫ compactCubicAffineToAmbient A b) (hQ.apply_symm_apply x).symm
  change ambientPatchHomeomorph b (ambientCoordinates (schemeComplexPoints.map (compactCubicAffineToAmbient A b) x)) =
    ambientPatchHomeomorph b (compactCubicAffineComplexPointsAt A b x).val
  apply congrArg (ambientPatchHomeomorph b)
  funext i
  change hD.symm (schemeComplexPoints.map (compactCubicAffineToAmbient A b) x) (e (MvPolynomial.X i)) =
    χ (affinePresentation A b (Ideal.Quotient.mk _ (MvPolynomial.X i)))
  rw [hMap]
  rfl

private def witnessCoordinates (x : Mumford.Cubic.WitnessAffine) : CompactAffineIndex → ℂ
  | none => x.val 0
  | some j => x.val j.val

private theorem witnessCoordinates_equation (x : Mumford.Cubic.WitnessAffine) :
    compactCubicAnalyticEquationAt witnessCoefficients false (witnessCoordinates x) = 0 := by
  have h := x.property
  change Mumford.Cubic.scaledCubicEquation (x.val 0) 1 (x.val 1) (x.val 2) (x.val 3) (x.val 4) = 0 at h
  rw [scaledFiniteWitness] at h
  have he : finiteEquation witnessCoefficients (x.val 0) 1 (x.val 1) (x.val 2) (x.val 3) (x.val 4) = 0 :=
    (mul_eq_zero.mp h).resolve_left (by norm_num)
  simpa [compactCubicAnalyticEquationAt, cubicHomogeneousEquation, witnessCoordinates, coord,
    show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
    show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide] using he

/-- A point of the finite witness chart as a native point of the
corresponding affine scheme. -/
def algebraicFiniteWitnessPoint (x : Mumford.Cubic.WitnessAffine) :
    schemeComplexPoints (affineSchemeOver ℂ (CompactAffineRingAt witnessCoefficients false)) :=
  (compactCubicAffineComplexPointsAt witnessCoefficients false).symm
    ⟨witnessCoordinates x, witnessCoordinates_equation x⟩

theorem algebraicFiniteWitnessPoint_isClosedImmersion (x : Mumford.Cubic.WitnessAffine) :
    IsClosedImmersion (algebraicFiniteWitnessPoint x).left := by
  let R := CompactAffineRingAt witnessCoefficients false
  let e := affineSchemePointHomeomorph R
  let z := algebraicFiniteWitnessPoint x
  let v := e.symm z
  have he : e v = z := e.apply_symm_apply z
  change IsClosedImmersion z.left
  rw [← he]
  change IsClosedImmersion ((affineComplexPointsOverEquiv R v).left)
  rw [affineComplexPointsOverEquiv_left]
  exact IsClosedImmersion.spec_of_surjective _ (fun a => ⟨algebraMap ℂ R a, v.commutes a⟩)

/-- The witness point in the glued compact cubic, defined over the
same complex base as the affine chart. -/
def compactAlgebraicWitnessPoint (x : Mumford.Cubic.WitnessAffine) :
    Spec (.of ℂ) ⟶ CubicAlgebraicDivisorGlobal.cubicDivisorScheme witnessCoefficients :=
  (algebraicFiniteWitnessPoint x).left ≫ compactCubicAffineOpenAt witnessCoefficients false

theorem compactAlgebraicWitnessPoint_isClosedImmersion (x : Mumford.Cubic.WitnessAffine) :
    IsClosedImmersion (compactAlgebraicWitnessPoint x) := by
  let R := CompactAffineRingAt witnessCoefficients false
  let a : Spec (.of ℂ) ⟶ Spec (.of R) := (algebraicFiniteWitnessPoint x).left
  let j := compactCubicAffineOpenAt witnessCoefficients false
  let f := compactAlgebraicWitnessPoint x
  let g := CubicAlgebraicBaseProjection.cubicDivisorProjection witnessCoefficients ≫
    OAI.PiExponent.ProjectiveLine.structureMap ℂ
  have h : f ≫ g = 𝟙 _ := by
    calc
      f ≫ g = a ≫ (j ≫ g) := Category.assoc _ _ _
      _ = a ≫ (affineSchemeOver ℂ R).hom :=
        congrArg (a ≫ ·) (compactCubicAffineOpenAt_over witnessCoefficients false)
      _ = _ := Over.w (algebraicFiniteWitnessPoint x)
  have : IsProper (f ≫ g) := h.symm ▸ inferInstanceAs (IsProper (𝟙 (Spec (.of ℂ))))
  have : IsProper g := CubicAlgebraicBaseProjection.cubicDivisor_proper witnessCoefficients
  have : IsProper f := IsProper.of_comp f g
  have : IsClosedImmersion a := algebraicFiniteWitnessPoint_isClosedImmersion x
  have : IsOpenImmersion j := compactCubicAffineOpenAt_isOpenImmersion _ _
  have : IsImmersion f := by
    change IsImmersion (a ≫ j)
    infer_instance
  apply IsClosedImmersion.of_isPreimmersion
  rw [← Set.image_univ]
  exact f.isClosedMap _ isClosed_univ

/-- This includes the two singular points of the compact witness. -/
theorem algebraicFiniteWitnessPoint_analytic (x : Mumford.Cubic.WitnessAffine) :
    ((compactCubicAffineAnalyticPatchAt witnessCoefficients false (algebraicFiniteWitnessPoint x)).val).val =
      witnessInclusion (finiteChartInclusion (affineWitnessToFiniteChart x)) := by
  unfold compactCubicAffineAnalyticPatchAt algebraicFiniteWitnessPoint
  rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, witnessInclusion_finite]
  change projectivePatchMap false 0 (patchCoordinates (witnessCoordinates x)) =
    finiteAmbientInclusion (affineWitnessToFiniteChart x).val
  unfold projectivePatchMap
  apply congrArg finiteAmbientInclusion
  refine Prod.ext ?_ ?_
  · rfl
  apply congrArg (Projectivization.mk' ℂ)
  apply Subtype.ext
  funext j
  fin_cases j <;> rfl

#print axioms compactCubicAffineComplexPoints
#print axioms compactCubicAffineAnalyticPatch
#print axioms compactCubicAffineAnalyticPatchAt
#print axioms compactCubicAmbientComplexPointsPatch
#print axioms compactCubicAffineAnalyticPatch_toAmbient
#print axioms algebraicFiniteWitnessPoint_analytic
#print axioms compactAlgebraicWitnessPoint_isClosedImmersion

end

end MumfordUpstream.CubicCompactAffineChart
