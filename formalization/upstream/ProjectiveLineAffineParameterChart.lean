import MumfordUpstream.CyclicPeriodProjectiveFibers
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SmoothSchemeManifold
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.Algebra.MvPolynomial

/-! Both actual projective-line charts in the polynomial coordinate
presentation used for smooth algebra submersions. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Set
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.PiExponent
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev P := MvPolynomial Unit ℂ
private abbrev e := MvPolynomial.uniqueAlgEquiv ℂ Unit

def oneVariableCharacterHomeomorph : ℂ ≃ₜ affineComplexPoints P where
  toEquiv := ⟨fun z => MvPolynomial.aeval (fun _ : Unit => z), fun x => x (MvPolynomial.X ()),
    fun z => MvPolynomial.aeval_X _ _, fun x => by ext i; cases i; simp⟩
  continuous_toFun := by
    apply (affineComplexPoints.continuous_iff _).mpr
    intro f
    change Continuous (fun z : ℂ => MvPolynomial.aeval (fun _ : Unit => z) f)
    have hf : Continuous (fun x : Unit → ℂ => MvPolynomial.eval x f) := MvPolynomial.continuous_eval f
    simpa only [MvPolynomial.aeval_eq_eval,Function.comp_def,id_eq] using
      hf.comp (continuous_pi (fun _ : Unit => continuous_id))
  continuous_invFun := (affineComplexPoints.continuous_iff _).mp continuous_id (MvPolynomial.X ())

def projectiveLineAffineParameterChart (i : Bool) :
    affineSchemeOver ℂ P ⟶ compactPeriodParameterLine :=
  affineAlgHomOverSpecEquiv ℂ ℂ[X] P e.symm.toAlgHom ≫
    Over.homMk (ProjectiveLine.chartMap ℂ i) (ProjectiveLine.chartMap_structureMap ℂ i)

private theorem parameterChartAffineIso (i : Bool) :
    (projectiveLineAffineParameterChart i).left =
      Spec.map e.toRingEquiv.toCommRingCatIso.inv ≫ ProjectiveLine.chartMap ℂ i := rfl

instance (i : Bool) : IsOpenImmersion (projectiveLineAffineParameterChart i).left := by
  rw [parameterChartAffineIso]
  let : IsOpenImmersion (ProjectiveLine.chartMap ℂ i) := ProjectiveLine.chartMap_isOpenImmersion ℂ i
  infer_instance

theorem range_projectiveLineAffineParameterChart (i : Bool) :
    range (projectiveLineAffineParameterChart i).left = range (ProjectiveLine.chartMap ℂ i) := by
  let k : Spec (.of P) ⟶ Spec (.of ℂ[X]) := Spec.map e.toRingEquiv.toCommRingCatIso.inv
  have hk : Function.Surjective k :=
    ConcreteCategory.bijective_of_isIso k.base |>.surjective
  have h := congrArg (fun f : Spec (.of P) ⟶ compactPeriodParameterLine.left => range f)
    (parameterChartAffineIso i)
  exact h.trans (show range ((ProjectiveLine.chartMap ℂ i) ∘ k) = _ by
    rw [Set.range_comp,hk.range_eq,Set.image_univ])

theorem exists_projectiveLineAffineParameterChart (x : compactPeriodParameterLine.left) :
    ∃ i : Bool, x ∈ range (projectiveLineAffineParameterChart i).left := by
  have h : x ∈ (⨆ i : Bool, (ProjectiveLine.chartMap ℂ i).opensRange) := by
    rw [ProjectiveLine.chartMap_cover]
    trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h
  exact ⟨i, (range_projectiveLineAffineParameterChart i).symm ▸ hi⟩

/-- The ordinary complex coordinate through any actual affine chart
of the compact parameter line. -/
def parameterChartOnComplexPoints {B : Over (Spec (CommRingCat.of ℂ))}
    (b : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion b.left] :
    OpenPartialHomeomorph ℂ (schemeComplexPoints B) :=
  ((SmoothSchemeManifold.isOpenEmbedding_affinePointMap (CommAlgCat.of ℂ P) b).comp
    oneVariableCharacterHomeomorph.isOpenEmbedding).toOpenPartialHomeomorph _

theorem parameterChartOnComplexPoints_apply {B : Over (Spec (CommRingCat.of ℂ))}
    (b : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion b.left] (z : ℂ) :
    parameterChartOnComplexPoints b z =
      schemeComplexPoints.affinePointMap (CommAlgCat.of ℂ P) b (oneVariableCharacterHomeomorph z) := rfl

theorem parameterChartOnComplexPoints_isOpenEmbedding {B : Over (Spec (CommRingCat.of ℂ))}
    (b : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion b.left] :
    IsOpenEmbedding (parameterChartOnComplexPoints b) :=
  (SmoothSchemeManifold.isOpenEmbedding_affinePointMap (CommAlgCat.of ℂ P) b).comp
    oneVariableCharacterHomeomorph.isOpenEmbedding

theorem mem_parameterChartOnComplexPoints_range_iff {B : Over (Spec (CommRingCat.of ℂ))}
    (b : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion b.left] (x : schemeComplexPoints B) :
    x ∈ range (parameterChartOnComplexPoints b) ↔ x.underlying ∈ range b.left := by
  have hRange : range (parameterChartOnComplexPoints b) = range (schemeComplexPoints.map b) := by
    change range (schemeComplexPoints.map b ∘
      affineSchemePointEquiv P ∘ oneVariableCharacterHomeomorph) = _
    rw [← Function.comp_assoc,Set.range_comp,oneVariableCharacterHomeomorph.surjective.range_eq,
      Set.image_univ,Set.range_comp,(affineSchemePointEquiv P).surjective.range_eq,Set.image_univ]
  rw [hRange,schemeComplexPoints.range_map_of_isOpenImmersion]
  rfl

theorem parameterChartOnComplexPoints_coordinate {B : Over (Spec (CommRingCat.of ℂ))}
    (b : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion b.left] (x : affineComplexPoints P) :
    (parameterChartOnComplexPoints b).symm (schemeComplexPoints.affinePointMap (CommAlgCat.of ℂ P) b x) =
      x (MvPolynomial.X ()) := by
  let e := parameterChartOnComplexPoints b
  let z := oneVariableCharacterHomeomorph.symm x
  have hz : e z = schemeComplexPoints.affinePointMap (CommAlgCat.of ℂ P) b x := by
    rw [show e z = _ from parameterChartOnComplexPoints_apply b z,
      show oneVariableCharacterHomeomorph z = x from Homeomorph.apply_symm_apply _ _]
  change e.symm _ = z
  rw [← hz]
  exact e.left_inv (by trivial : z ∈ e.source)

#print axioms exists_projectiveLineAffineParameterChart
#print axioms parameterChartOnComplexPoints_coordinate

end
end MumfordUpstream.RelativeBoundaryCoordinates
