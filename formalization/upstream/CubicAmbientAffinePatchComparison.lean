import MumfordUpstream.CubicCompactAmbientPointHomeomorph
import MumfordUpstream.CubicWitnessFiniteAmbientPoints
import MumfordUpstream.CubicCompactPivotChart

/-! On the finite affine chart, the global complex-point comparison gives
the same normalized coordinates as the explicit affine polynomial model. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open CubicCompactAffineChart CubicProjectiveBaseTransition CubicProjectiveBaseLocalization
open CubicCompactPivotChart
open CubicWitnessFiniteAffineAmbient CubicRelativePurity
open CubicProjectiveTopology CubicAmbientTopology
open Mumford.Cubic.Toric
open Mumford.Cubic (ProjectivePatchIndex dehomogenizedLift)
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open SpaceChart.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev index := (0 : Fin 5)
private abbrev s (R : Type) [CommRing R] (p : Fin 5) : MvPolynomial (Fin 5) R := X p
private abbrev hs (R : Type) [CommRing R] (p : Fin 5) : s R p ∈ gradedCoordinates R 1 :=
  X_mem_homogeneousSubmodule_one R p

private theorem standardChartRing (p : Fin 5) :
    (chartRingEquiv ℂ p).toRingHom =
      ProjectiveChartToPolynomial.projectiveChartToPolynomial 4 p := by
  have hd : dehomogenizeAux ℂ p = DehomogenizationC.Algebraic.Dehomogenization.dehomogenize p := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [dehomogenizeAux_C]
      simp
    · intro j
      by_cases h : j = p
      · subst j
        simp [dehomogenizeAux_X_self]
      · simp [dehomogenizeAux_X_ne, h]
  ext q : 1
  obtain ⟨n, t, ht, rfl⟩ := q.mk_surjective _ (hs ℂ p)
  change dehomogenizeAt ℂ p (Away.mk _ _ n t ht) =
    ProjectiveChartToPolynomial.projectiveChartToPolynomial 4 p (Away.mk _ _ n t ht)
  rw [dehomogenizeAt_mk, ProjectiveChartToPolynomial.projectiveChartToPolynomial_mk]
  exact RingHom.congr_fun hd t

private theorem complexChartInsertion (p : Fin 5) (t : MvPolynomial (Fin 5) ℂ) (h : t = s ℂ p)
    (ht : t ∈ gradedCoordinates ℂ 1) :
    Spec.map ((AwayCongr.awayCongr (𝒜 := gradedCoordinates ℂ) h).trans
      (chartRingEquiv ℂ p)).toCommRingCatIso.hom ≫
        Proj.awayι (gradedCoordinates ℂ) t ht one_pos =
      ProjectiveChart.projectiveAffineChartMap 4 p := by
  subst t
  have he : (AwayCongr.awayCongr (𝒜 := gradedCoordinates ℂ) (rfl : s ℂ p = s ℂ p)).trans
      (chartRingEquiv ℂ p) = chartRingEquiv ℂ p := by
    ext q
    rfl
  rw [he]
  have he := ProjectiveChart.projectiveCoordinateIsoSpec_inv_ι 4 p
  change ProjectiveChart.projectiveAffineChartMap 4 p =
    Spec.map (CommRingCat.ofHom (ProjectiveChartToPolynomial.projectiveChartToPolynomial 4 p)) ≫
      Proj.awayι (gradedCoordinates ℂ) (s ℂ p) (hs ℂ p) one_pos at he
  symm
  change ProjectiveChart.projectiveAffineChartMap 4 p =
    Spec.map (CommRingCat.ofHom (chartRingEquiv ℂ p).toRingHom) ≫
      Proj.awayι (gradedCoordinates ℂ) (s ℂ p) (hs ℂ p) one_pos
  rw [standardChartRing]
  exact he

theorem coefficientChartComm (p : Fin 5) (f : chartBase →+* ℂ) :
    ProjectiveChart.projectiveAffineChartMap 4 p ≫ coefficientProjectiveMap f =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := {j : Fin 5 // j ≠ p}) f)) ≫
        Spec.map (chartRingEquiv chartBase p).toCommRingCatIso.hom ≫
          Proj.awayι (gradedCoordinates chartBase) (s chartBase p) (hs chartBase p) one_pos := by
  let g := coefficientGraded f
  let t := g (s chartBase p)
  let ht : t ∈ gradedCoordinates ℂ 1 := g.map_mem (hs chartBase p)
  let E := imageChartEquiv f p
  have hi : Spec.map E.toCommRingCatIso.hom ≫ Proj.awayι (gradedCoordinates ℂ) t ht one_pos =
      ProjectiveChart.projectiveAffineChartMap 4 p :=
    complexChartInsertion p t (coefficientGraded_X f p) ht
  have he : Proj.awayι (gradedCoordinates ℂ) t ht one_pos ≫ coefficientProjectiveMap f =
      Spec.map (CommRingCat.ofHom (Away.map g (s chartBase p))) ≫
        Proj.awayι (gradedCoordinates chartBase) (s chartBase p) (hs chartBase p) one_pos :=
    Proj.awayι_comp_map g (coefficientGraded_irrelevant_le f) one_pos (s chartBase p) (hs chartBase p)
  rw [← hi, Category.assoc, he]
  simp only [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun a => Spec.map (CommRingCat.ofHom a) ≫
    Proj.awayι (gradedCoordinates chartBase) (s chartBase p) (hs chartBase p) one_pos)
    (awayMap_normalized f p)

/-- The complex point on any affine pivot chart of the compact ambient
scheme is the one given by the normalized analytic patch coordinates. -/
theorem compactAmbientPointHomeomorph_pivot (b : Bool) (p : Fin 5)
    (u : ProjectivePatchIndex p → ℂ) :
    (compactAmbientPointHomeomorph (projectivePatchMap b p u)).left =
      Spec.map (CommRingCat.ofHom ((eval (fun j : {j : Fin 5 // j ≠ p} =>
        u ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩)).comp
          (MvPolynomial.map (baseEval (u (baseCoord p)))))) ≫ ambientPivotChart b p := by
  let v (j : {j : Fin 5 // j ≠ p}) := u ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩
  let t := u (baseCoord p)
  let w := DehomogenizationC.Algebraic.Dehomogenization.insertOne p v
  have hw : w ≠ 0 := ProjectiveChartPoint.insertOne_ne_zero 4 p v
  have hV : (fibreNormalized p u).val = w := by
    funext j
    by_cases hj : j = p
    · subst j
      simp [fibreNormalized, dehomogenizedLift, w]
    · simp [fibreNormalized, dehomogenizedLift, w, v, hj]
  have hA : compactAmbientPointHomeomorph (projectivePatchMap b p u) =
      compactAmbientChartPoint b (t, Projectivization.mk ℂ w hw) := by
    unfold projectivePatchMap
    rw [show fibreNormalized p u = ⟨w,hw⟩ from Subtype.ext hV]
    cases b <;> rfl
  rw [hA, chartPoint_vector]
  have h := congrArg Over.Hom.left
    (ProjectiveScheme.projectiveAffineSchemePoint_eq_projectivization 4 p v)
  rw [ProjectiveScheme.projectiveAffineSchemePoint_left, ProjectiveScheme.projectivizationSchemePoint_left] at h
  change Spec.map (CommRingCat.ofHom (eval v)) ≫ ProjectiveChart.projectiveAffineChartMap 4 p =
    ProjectiveVectorPoint.projectiveVectorPoint w hw at h
  change (ProjectiveVectorPoint.projectiveVectorPoint w hw ≫
    coefficientProjectiveMap (baseEval t)) ≫ chartImmersion b = _
  rw [← h, Category.assoc (Spec.map _), coefficientChartComm p]
  unfold ambientPivotChart
  simp only [Category.assoc, ← Spec.map_comp_assoc]
  rfl

private abbrev patchCoordinates (v : Fin 5 → ℂ) : FibreIndex → ℂ := fun j => v j.val
private abbrev vectorAtPatch (v : Fin 5 → ℂ) : Fibre :=
  DehomogenizationC.Algebraic.Dehomogenization.insertOne index (patchCoordinates v)

private theorem witnessEvaluation_map (v : Fin 5 → ℂ) :
    (MvPolynomial.eval v).comp witnessAffinePolynomialEquiv.symm.toRingHom =
      (MvPolynomial.eval (patchCoordinates v)).comp (MvPolynomial.map (baseEval (v 0))) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.map_C, eval_C]
    change eval v (witnessAffinePolynomialEquiv.symm (C a)) = baseEval (v 0) a
    have ha : ∀ a : chartBase, eval v (witnessAffinePolynomialEquiv.symm (C a)) =
        baseEval (v 0) a := by
      have hE : ((eval v).comp witnessAffinePolynomialEquiv.symm.toRingHom).comp
          (C : chartBase →+* FibreChartPolynomial) = baseEval (v 0) := by
        apply Polynomial.ringHom_ext
        · intro t
          change eval v (witnessAffinePolynomialEquiv.symm (C (Polynomial.C t))) = _
          simp only [show C (Polynomial.C t) = algebraMap ℂ FibreChartPolynomial t from rfl,
            AlgEquiv.commutes, algebraMap_eq, eval_C]
          exact ((Polynomial.aeval (v 0)).commutes t).symm
        · have hs : witnessAffinePolynomialEquiv (MvPolynomial.X 0) = C Polynomial.X := by
            simp [witnessAffinePolynomialEquiv, witnessAffineIndex]
          change eval v (witnessAffinePolynomialEquiv.symm (C Polynomial.X)) = _
          rw [← hs, AlgEquiv.symm_apply_apply, eval_X]
          exact (Polynomial.aeval_X (v 0)).symm
      intro t
      exact RingHom.congr_fun hE t
    exact ha a
  · intro j
    have hs : witnessAffinePolynomialEquiv (MvPolynomial.X j.val) = MvPolynomial.X j := by
      simp [witnessAffinePolynomialEquiv, witnessAffineIndex, j.property]
    change eval v (witnessAffinePolynomialEquiv.symm (X j)) = eval (patchCoordinates v) (map (baseEval (v 0)) (X j))
    rw [MvPolynomial.map_X, eval_X, ← hs, AlgEquiv.symm_apply_apply, eval_X]

private theorem normalizedPointChart (v : Fin 5 → ℂ) :
    (witnessFiniteAmbientEvaluation v).left ≫ witnessFiniteAffineEmbedding =
      (affineBaseVectorPoint (v 0) (vectorAtPatch v)
        (ProjectiveChartPoint.insertOne_ne_zero 4 index (patchCoordinates v))).left ≫ chartImmersion false := by
  have hv : vectorAtPatch v ≠ 0 := ProjectiveChartPoint.insertOne_ne_zero 4 index (patchCoordinates v)
  have hx : ProjectiveScheme.projectiveAffineSchemePoint 4 index (patchCoordinates v) =
      ProjectiveScheme.projectivizationSchemePoint 4
        (Projectivization.mk ℂ (vectorAtPatch v)
          (ProjectiveChartPoint.insertOne_ne_zero 4 index (patchCoordinates v))) := by
    exact ProjectiveScheme.projectiveAffineSchemePoint_eq_projectivization 4 index (patchCoordinates v)
  have h := congrArg Over.Hom.left hx
  rw [ProjectiveScheme.projectiveAffineSchemePoint_left, ProjectiveScheme.projectivizationSchemePoint_left] at h
  change Spec.map (CommRingCat.ofHom (eval (patchCoordinates v))) ≫
    ProjectiveChart.projectiveAffineChartMap 4 index =
    ProjectiveVectorPoint.projectiveVectorPoint (vectorAtPatch v) hv at h
  change (witnessFiniteAmbientEvaluation v).left ≫ witnessFiniteAffineEmbedding =
    (ProjectiveVectorPoint.projectiveVectorPoint (vectorAtPatch v) hv ≫
      coefficientProjectiveMap (baseEval (v 0))) ≫ chartImmersion false
  rw [← h, Category.assoc (Spec.map _), coefficientChartComm index]
  change Spec.map (CommRingCat.ofHom (eval v)) ≫ witnessFiniteAffineEmbedding = _
  have hW := witnessFiniteAmbientAffineIso_embedding
  change Spec.map witnessAffinePolynomialEquiv.toRingEquiv.toCommRingCatIso.inv ≫
    compactCubicAmbientOpenAt false = witnessFiniteAffineEmbedding at hW
  rw [← hW]
  have hm : Spec.map (CommRingCat.ofHom (eval v)) ≫
      Spec.map witnessAffinePolynomialEquiv.toRingEquiv.toCommRingCatIso.inv =
      Spec.map (CommRingCat.ofHom (eval (patchCoordinates v))) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := FibreIndex) (baseEval (v 0)))) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (Spec.map ∘ CommRingCat.ofHom) (witnessEvaluation_map v)
  have ht := congrArg (fun f =>
    f ≫ Spec.map (chartRingEquiv chartBase index).toCommRingCatIso.hom ≫
      Proj.awayι (gradedCoordinates chartBase) (s chartBase index) (hs chartBase index) one_pos ≫
        chartImmersion false) hm
  rw [← Category.assoc]
  apply ht.trans
  simp only [Category.assoc]

/-- The comparison of compact ambient spaces restricts to the verified
ordinary affine chart, with the same coordinate evaluations. -/
theorem compactAmbientPointHomeomorph_witnessAffine
    (x : schemeComplexPoints (affineSchemeOver ℂ NewtonAmbientRing)) :
    compactAmbientPointHomeomorph (witnessFiniteAmbientAnalyticPatch x).val =
      schemeComplexPoints.map witnessFiniteAmbientOpenOver x := by
  obtain ⟨χ, rfl⟩ := (affineSchemePointHomeomorph NewtonAmbientRing).surjective x
  let v : Fin 5 → ℂ := fun j => χ (MvPolynomial.X j)
  have hχ : χ = MvPolynomial.aeval v := by
    apply MvPolynomial.algHom_ext
    intro j
    exact (MvPolynomial.aeval_X v j).symm
  rw [hχ]
  change compactAmbientPointHomeomorph (witnessFiniteAmbientAnalyticPatch (witnessFiniteAmbientEvaluation v)).val =
    schemeComplexPoints.map witnessFiniteAmbientOpenOver (witnessFiniteAmbientEvaluation v)
  rw [witnessFiniteAmbientAnalyticPatch_eval]
  have hp : projectivePatchMap false 0 (witnessToFinitePatch v) = finiteAmbientInclusion
      (v 0, Projectivization.mk ℂ (vectorAtPatch v)
        (ProjectiveChartPoint.insertOne_ne_zero 4 index (patchCoordinates v))) := by
    change finiteAmbientInclusion ((witnessToFinitePatch v) (baseCoord 0), _) = _
    apply congrArg finiteAmbientInclusion
    refine Prod.ext rfl ?_
    have hv : (fibreNormalized 0 (witnessToFinitePatch v)).val = vectorAtPatch v := by
      funext j
      fin_cases j <;>
        simp [fibreNormalized, Mumford.Cubic.dehomogenizedLift, witnessToFinitePatch,
          vectorAtPatch, patchCoordinates, index, DehomogenizationC.Algebraic.Dehomogenization.insertOne]
      all_goals exact congrArg v (by decide)
    exact congrArg (Projectivization.mk' ℂ) (Subtype.ext hv)
  rw [hp, compactAmbientPointHomeomorph_finite]
  apply Over.OverMorphism.ext
  have he := chartPoint_vector false (v 0) (vectorAtPatch v)
    (ProjectiveChartPoint.insertOne_ne_zero 4 index (patchCoordinates v))
  change _ = (witnessFiniteAmbientEvaluation v).left ≫
    (witnessFiniteAmbientAffineIso.hom ≫ compactCubicAmbientOpenOver false).left
  rw [witnessFiniteAmbientAffineIso_embedding]
  exact he.trans (normalizedPointChart v).symm

#print axioms compactAmbientPointHomeomorph_witnessAffine
#print axioms compactAmbientPointHomeomorph_pivot

end

end MumfordUpstream.CubicAlgebraicAmbient
