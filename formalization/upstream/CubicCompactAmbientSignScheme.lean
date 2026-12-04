import MumfordUpstream.CubicCompactAmbientPointHomeomorph

/-! The covering involution on the compact analytic ambient space
is induced by a scheme involution of the actual projective bundle. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open CubicProjectiveBaseTransition CubicProjectiveTopology CubicAmbientTopology
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def signScales (R : Type) [CommRing R] (j : Fin 5) : Rˣ := if j = 4 then -1 else 1

private theorem signScales_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (fun j => Units.map f (signScales R j)) = signScales S := by
  funext j
  apply Units.ext
  by_cases h : j = 4 <;> simp [signScales, h]

abbrev chartSign (R : Type) [CommRing R] :=
  (projectiveDiagonalIso (signScales R)).hom

private theorem chartSign_sq (R : Type) [CommRing R] : chartSign R ≫ chartSign R = 𝟙 _ := by
  have hs : (fun j => (signScales R j)⁻¹) = signScales R := by
    funext j
    by_cases h : j = 4 <;> simp [signScales, h]
  have hi : (projectiveDiagonalIso (signScales R)).inv = chartSign R := by
    change Proj.map (coordinateScaleGraded (fun j => (signScales R j)⁻¹)) _ = _
    simp only [hs]
    rfl
  exact (congrArg (chartSign R ≫ ·) hi.symm).trans (projectiveDiagonalIso (signScales R)).hom_inv_id

set_option maxHeartbeats 3800000 in
private theorem diagonalMap_comm {R : Type} [CommRing R] (d e : Fin 5 → Rˣ) :
    (projectiveDiagonalIso d).hom ≫ (projectiveDiagonalIso e).hom =
      (projectiveDiagonalIso e).hom ≫ (projectiveDiagonalIso d).hom := by
  change Proj.map (coordinateScaleGraded d) _ ≫ Proj.map (coordinateScaleGraded e) _ =
    Proj.map (coordinateScaleGraded e) _ ≫ Proj.map (coordinateScaleGraded d) _
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1
  have h : (coordinateScaleGraded d).toRingHom.comp (coordinateScaleGraded e).toRingHom =
      (coordinateScaleGraded e).toRingHom.comp (coordinateScaleGraded d).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply]
      change coordinateScaleGraded d (coordinateScaleGraded e (C a)) = _
      simp
    · intro j
      change coordinateScaleGraded d (coordinateScaleGraded e (X j)) =
        coordinateScaleGraded e (coordinateScaleGraded d (X j))
      simp only [coordinateScaleGraded_X, map_mul, coordinateScaleGraded_C,
        mul_left_comm]
  apply DFunLike.ext
  intro q
  exact RingHom.congr_fun h q

private theorem coefficientMap_sign {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    coefficientProjectiveMap f ≫ chartSign R = chartSign S ≫ coefficientProjectiveMap f := by
  have h := coefficientProjectiveMap_diagonal f (signScales R)
  rw [signScales_map] at h
  exact h

private theorem chartSign_overlap (b : Bool) :
    chartSign overlapBase ≫ overlapToChart b = overlapToChart b ≫ chartSign chartBase := by
  cases b
  · change chartSign overlapBase ≫ overlapToFinite = overlapToFinite ≫ chartSign chartBase
    let sT := chartSign overlapBase
    let sB := chartSign chartBase
    let a := (projectiveDiagonalIso finiteCoordinateScales).hom
    let c := coefficientProjectiveMap baseInversion.toRingHom
    let l := coefficientProjectiveMap (algebraMap chartBase overlapBase)
    have hC : c ≫ sT = sT ≫ c := coefficientMap_sign _
    have hL : l ≫ sB = sT ≫ l := coefficientMap_sign _
    have hA : sT ≫ a = a ≫ sT := diagonalMap_comm _ _
    change sT ≫ a ≫ c ≫ l = (a ≫ c ≫ l) ≫ sB
    calc
      _ = (sT ≫ a) ≫ c ≫ l := (Category.assoc _ _ _).symm
      _ = (a ≫ sT) ≫ c ≫ l := congrArg (· ≫ c ≫ l) hA
      _ = a ≫ sT ≫ c ≫ l := Category.assoc _ _ _
      _ = a ≫ (sT ≫ c) ≫ l := congrArg (a ≫ ·) (Category.assoc _ _ _).symm
      _ = a ≫ (c ≫ sT) ≫ l := congrArg (fun f => a ≫ f ≫ l) hC.symm
      _ = a ≫ c ≫ sT ≫ l := congrArg (a ≫ ·) (Category.assoc _ _ _)
      _ = a ≫ c ≫ l ≫ sB := congrArg (fun f => a ≫ c ≫ f) hL.symm
      _ = _ := by simp only [Category.assoc]
  · exact (coefficientMap_sign (algebraMap chartBase overlapBase)).symm

private def signCocone : Cocone ambientDiagram :=
  WidePushoutShape.mkCocone (chartSign overlapBase ≫ overlapImmersion)
    (fun b => chartSign chartBase ≫ chartImmersion b)
    (fun b => by
      change overlapToChart b ≫ chartSign chartBase ≫ chartImmersion b =
        chartSign overlapBase ≫ overlapImmersion
      rw [← Category.assoc, ← chartSign_overlap, Category.assoc, ambientChartOverlap_comm])

def cubicAmbientSign : cubicAmbientScheme ⟶ cubicAmbientScheme := colimit.desc ambientDiagram signCocone

@[reassoc] theorem cubicAmbientSign_chart (b : Bool) :
    chartImmersion b ≫ cubicAmbientSign = chartSign chartBase ≫ chartImmersion b :=
  colimit.ι_desc signCocone (some b)

private theorem cubicAmbientSign_overlap :
    overlapImmersion ≫ cubicAmbientSign = chartSign overlapBase ≫ overlapImmersion :=
  colimit.ι_desc signCocone none

theorem cubicAmbientSign_sq : cubicAmbientSign ≫ cubicAmbientSign = 𝟙 _ := by
  apply colimit.hom_ext
  intro j
  cases j with
  | none =>
    change overlapImmersion ≫ cubicAmbientSign ≫ cubicAmbientSign = overlapImmersion ≫ 𝟙 _
    rw [← Category.assoc, cubicAmbientSign_overlap, Category.assoc, cubicAmbientSign_overlap,
      ← Category.assoc, chartSign_sq, Category.id_comp, Category.comp_id]
  | some b =>
    change chartImmersion b ≫ cubicAmbientSign ≫ cubicAmbientSign = chartImmersion b ≫ 𝟙 _
    rw [← Category.assoc, cubicAmbientSign_chart, Category.assoc, cubicAmbientSign_chart,
      ← Category.assoc, chartSign_sq, Category.id_comp, Category.comp_id]

private theorem cubicAmbientSign_over : cubicAmbientSign ≫ compactAmbientSchemeOver.hom =
    compactAmbientSchemeOver.hom := by
  have hc (b : Bool) : chartImmersion b ≫ cubicAmbientSign ≫ compactAmbientSchemeOver.hom =
      chartImmersion b ≫ compactAmbientSchemeOver.hom := by
    have h := (ambientChartOver b).w
    change chartImmersion b ≫ compactAmbientSchemeOver.hom =
      projectiveStructure chartBase ≫ ambientAffineLine.hom at h
    rw [← Category.assoc, cubicAmbientSign_chart, Category.assoc, h]
    rw [← Category.assoc, projectiveDiagonalIso_over]
  apply colimit.hom_ext
  intro j
  cases j with
  | none =>
    change overlapImmersion ≫ cubicAmbientSign ≫ compactAmbientSchemeOver.hom =
      overlapImmersion ≫ compactAmbientSchemeOver.hom
    rw [← ambientChartOverlap_comm true, Category.assoc, hc, ← Category.assoc]
  | some b =>
    exact hc b

def cubicAmbientSignOver : compactAmbientSchemeOver ⟶ compactAmbientSchemeOver :=
  Over.homMk cubicAmbientSign cubicAmbientSign_over

theorem cubicAmbientSignOver_sq : cubicAmbientSignOver ≫ cubicAmbientSignOver = 𝟙 _ :=
  Over.OverMorphism.ext cubicAmbientSign_sq

private theorem signScale_vector (v : Fibre) :
    diagonalVector (signScales ℂ) v = signVector v := by
  funext j
  fin_cases j <;> simp [diagonalVector, signScales, signVector]

private theorem chartSign_vectorPoint (t : ℂ) (v : Fibre) (hv : v ≠ 0) :
    ∃ hw : signVector v ≠ 0,
      (affineBaseVectorPoint t v hv).left ≫ chartSign chartBase =
        (affineBaseVectorPoint t (signVector v) hw).left := by
  have hd : diagonalVector (signScales ℂ) v ≠ 0 := by
    intro h
    apply hv
    funext j
    have h' : (signScales ℂ j : ℂ) * v j = 0 := congrFun h j
    exact (mul_eq_zero.mp h').resolve_left (signScales ℂ j).ne_zero
  have hd' : signVector v ≠ 0 := signScale_vector v ▸ hd
  refine ⟨hd', ?_⟩
  let f := coefficientProjectiveMap (baseEval t)
  change (ProjectiveVectorPoint.projectiveVectorPoint v hv ≫ f) ≫ chartSign chartBase =
    ProjectiveVectorPoint.projectiveVectorPoint (signVector v) hd' ≫ f
  rw [Category.assoc, coefficientMap_sign, ← Category.assoc, projectiveVectorPoint_diagonal _ _ _ hd]
  have h : ProjectiveVectorPoint.projectiveVectorPoint (diagonalVector (signScales ℂ) v) hd =
      ProjectiveVectorPoint.projectiveVectorPoint (signVector v) hd' := by congr 1; exact signScale_vector v
  exact congrArg (· ≫ f) h

/-- The comparison on the full compact ordinary complex-point spaces
intertwines the algebraic and analytic covering involutions. -/
theorem compactAmbientPointHomeomorph_equivariant (x : CompactAmbient) :
    compactAmbientPointHomeomorph (ambientSignHomeomorphism x) =
      schemeComplexPoints.map cubicAmbientSignOver (compactAmbientPointHomeomorph x) := by
  have h (b : Bool) (t : ℂ) (v : Fibre) (hv : v ≠ 0) :
      ∀ hw : signVector v ≠ 0,
        (compactAmbientChartPoint b (t, Projectivization.mk ℂ (signVector v) hw)).left =
          (compactAmbientChartPoint b (t, Projectivization.mk ℂ v hv)).left ≫ cubicAmbientSign := by
    intro hw
    have he := chartSign_vectorPoint t v hv
    obtain ⟨_,he⟩ := he
    have hv' := chartPoint_vector b t v hv
    have hw' := chartPoint_vector b t (signVector v) hw
    rw [hw', hv', Category.assoc, cubicAmbientSign_chart, ← Category.assoc, he]
  induction x using Quotient.inductionOn with
  | h x =>
    cases x with
    | inl p =>
      obtain ⟨t, q⟩ := p
      induction q using Projectivization.ind with
      | h v hv =>
        obtain ⟨hw,_⟩ := chartSign_vectorPoint t v hv
        change compactAmbientPointHomeomorph
          (finiteAmbientInclusion (t, projectiveSign (Projectivization.mk ℂ v hv))) = _
        rw [show projectiveSign (Projectivization.mk ℂ v hv) =
          Projectivization.mk ℂ (signVector v) hw from projectiveSign_mk_eq ⟨signVector v, hw⟩ 1
            (by simp)]
        exact Over.OverMorphism.ext (h false t v hv hw)
    | inr p =>
      obtain ⟨t, q⟩ := p
      induction q using Projectivization.ind with
      | h v hv =>
        obtain ⟨hw,_⟩ := chartSign_vectorPoint t v hv
        change compactAmbientPointHomeomorph
          (infinityAmbientInclusion (t, projectiveSign (Projectivization.mk ℂ v hv))) = _
        rw [show projectiveSign (Projectivization.mk ℂ v hv) =
          Projectivization.mk ℂ (signVector v) hw from projectiveSign_mk_eq ⟨signVector v, hw⟩ 1
            (by simp)]
        exact Over.OverMorphism.ext (h true t v hv hw)

#print axioms cubicAmbientSign_sq
#print axioms compactAmbientPointHomeomorph_equivariant

end

end MumfordUpstream.CubicAlgebraicAmbient
