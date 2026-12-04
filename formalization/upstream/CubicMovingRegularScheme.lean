import MumfordUpstream.CubicFamilyAlgebraicAnalytic
import MumfordUpstream.CubicFamilyInteriorCohomology
import MumfordUpstream.CubicCompactPivotRegularLocus
import MumfordUpstream.CyclicPeriodProjectiveFibers
import MumfordUpstream.SmoothFromClosedPointCharts

/-! The regular open of each certified compact cubic corresponds to
the smooth algebraic open obtained by deleting the two section points. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAlgebraicBaseProjection CubicAlgebraicDivisorGlobal CubicCompactPivotChart
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.PiExponent.ProjectiveLine (structureMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev A (q : CubicPlaneParameter) := coefficients q.rows q.2
private abbrev X (q : CubicPlaneParameter) := cubicFamilyAlgebraicOver (A q)
private abbrev e (q : CubicPlaneParameter) := movingCubicPointHomeomorph (A q)

theorem cubicFamilyAlgebraicOver_proper (q : CubicPlaneParameter) : IsProper (X q).hom :=
  cubicDivisor_proper (A q)

private theorem underlying_isClosed {Z : Over (Spec (.of ℂ))} (hZ : IsProper Z.hom)
    (x : schemeComplexPoints Z) : IsClosed {schemeComplexPoints.underlying x} := by
  let : IsProper Z.hom := hZ
  let : IsProper (x.left ≫ Z.hom) := x.w.symm ▸ (inferInstance : IsProper (𝟙 _))
  let : IsProper x.left := IsProper.of_comp x.left Z.hom
  have hClosed : IsClosed (x.left '' (univ : Set (Spec (.of ℂ)))) :=
    x.left.isClosedMap _ isClosed_univ
  have hPoint (i j : (Spec (.of ℂ) : Scheme)) : i = j := Subsingleton.elim _ _
  have hRange : x.left '' (univ : Set (Spec (.of ℂ))) = {schemeComplexPoints.underlying x} := by
    ext y
    constructor
    · rintro ⟨i,_,rfl⟩
      have hi : i = (schemeComplexPoints.basePoint : (Spec (.of ℂ) : Scheme)) :=
        hPoint i schemeComplexPoints.basePoint
      rw [hi]
      rfl
    · rintro rfl
      exact ⟨schemeComplexPoints.basePoint, mem_univ _, rfl⟩
  rwa [hRange] at hClosed

variable (q : CubicPlaneParameter)
variable (hJ : cubicProjectiveJacobianLocus (A q) = range (movingSectionAmbientPoint q.rows q.2))

def movingCubicDeletedPoints : Set (X q).left :=
  range (fun i : Fin 2 => schemeComplexPoints.underlying (e q (cubicFamilySingularFibrePoint q hJ i)))

private theorem movingCubicDeletedPoints_closed : IsClosed (movingCubicDeletedPoints q hJ) := by
  let f (i : Fin 2) := schemeComplexPoints.underlying (e q (cubicFamilySingularFibrePoint q hJ i))
  have he : range f = ⋃ i : Fin 2, {f i} := by ext x; simp [Set.mem_range,eq_comm]
  change IsClosed (range f)
  rw [he]
  exact isClosed_iUnion_of_finite (fun i => underlying_isClosed (cubicFamilyAlgebraicOver_proper q) _)

def movingCubicRegularOpen : (X q).left.Opens :=
  ⟨(movingCubicDeletedPoints q hJ)ᶜ,(movingCubicDeletedPoints_closed q hJ).isOpen_compl⟩

def movingCubicRegularOver : Over (Spec (.of ℂ)) :=
  Over.mk ((movingCubicRegularOpen q hJ).ι ≫ (X q).hom)

def movingCubicRegularInclusion : movingCubicRegularOver q hJ ⟶ X q :=
  Over.homMk (movingCubicRegularOpen q hJ).ι rfl

instance : IsOpenImmersion (movingCubicRegularInclusion q hJ).left :=
  inferInstanceAs (IsOpenImmersion (movingCubicRegularOpen q hJ).ι)

theorem movingCubicRegularOpen_mem_iff (x : CubicFamilyFibre q) :
    schemeComplexPoints.underlying (e q x) ∈ movingCubicRegularOpen q hJ ↔
      x ∈ cubicFamilyOpen q := by
  change _ ∉ movingCubicDeletedPoints q hJ ↔ x.val ∉ range _
  apply not_congr
  constructor
  · rintro ⟨i,hi⟩
    have he := (schemeComplexPoints_underlying_injective (X q)) hi
    exact ⟨i,congrArg Subtype.val ((e q).injective he)⟩
  · rintro ⟨i,hi⟩
    have he : cubicFamilySingularFibrePoint q hJ i = x := Subtype.ext hi
    exact ⟨i, congrArg (fun z => schemeComplexPoints.underlying (e q z)) he⟩

instance movingCubicRegularOver_smooth : Smooth (movingCubicRegularOver q hJ).hom := by
  let Z := X q
  let U := movingCubicRegularOpen q hJ
  let : IsProper Z.hom := cubicFamilyAlgebraicOver_proper q
  let : LocallyOfFinitePresentation Z.hom :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := Z.hom)).mpr inferInstance
  let : LocallyOfFinitePresentation (U.ι ≫ Z.hom) := inferInstance
  change Smooth (U.ι ≫ Z.hom)
  apply smooth_of_closedPoint_smoothLocus
  intro u hu
  let y : schemeComplexPoints Z := Over.homMk (u ≫ U.ι) (by rw [Category.assoc]; exact hu)
  let x := (e q).symm y
  have hy : e q x = y := (e q).apply_symm_apply y
  have hx0 : schemeComplexPoints.underlying (e q x) ∈ U := by
    rw [hy]
    exact (u schemeComplexPoints.basePoint).property
  have hx := (movingCubicRegularOpen_mem_iff q hJ x).mp hx0
  have hr : x.val ∉ cubicProjectiveJacobianLocus (A q) := by
    rw [hJ]
    exact hx
  have hAmb : (u ≫ U.ι) ≫ cubicDivisorToAmbient (A q) = (compactAmbientPointHomeomorph x.val).left := by
    have h := movingCubicPointHomeomorph_inclusion (A q) x
    rw [hy] at h
    exact congrArg Over.Hom.left h
  have hh := mem_smoothLocus_of_analytic_regular (A q) (u ≫ U.ι) x.property hr hAmb
  rw [show (default : ↥(Spec (.of ℂ))) = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _] at hh
  change u (IsLocalRing.closedPoint ℂ) ∈ U.ι ⁻¹ᵁ Z.hom.smoothLocus at hh
  rwa [Scheme.Hom.preimage_smoothLocus_eq] at hh

def movingCubicRegularPointHomeomorph :
    cubicFamilyOpen q ≃ₜ schemeComplexPoints (movingCubicRegularOver q hJ) := by
  let j := movingCubicRegularInclusion q hJ
  let R : Set (schemeComplexPoints (X q)) := schemeComplexPoints.underlying ⁻¹' range j.left
  have hR : ∀ x : CubicFamilyFibre q, e q x ∈ R ↔ x ∈ cubicFamilyOpen q := by
    intro x
    change schemeComplexPoints.underlying (e q x) ∈ range (movingCubicRegularOpen q hJ).ι ↔ _
    rw [← Scheme.Hom.coe_opensRange,(movingCubicRegularOpen q hJ).opensRange_ι]
    exact movingCubicRegularOpen_mem_iff q hJ x
  exact ((e q).subtype (fun x => (hR x).symm)).trans
    (schemeComplexPoints.openImmersionPointHomeomorph j).symm

theorem movingCubicRegularInclusion_points_compl_finite :
    ((range (schemeComplexPoints.map (movingCubicRegularInclusion q hJ)))ᶜ :
      Set (schemeComplexPoints (X q))).Finite := by
  rw [schemeComplexPoints.range_map_of_isOpenImmersion]
  have hEq : ((schemeComplexPoints.underlying ⁻¹' range (movingCubicRegularInclusion q hJ).left)ᶜ :
      Set (schemeComplexPoints (X q))) =
      range (fun i : Fin 2 => e q (cubicFamilySingularFibrePoint q hJ i)) := by
    ext w
    change (schemeComplexPoints.underlying w ∉ range (movingCubicRegularOpen q hJ).ι) ↔ _
    rw [← Scheme.Hom.coe_opensRange, (movingCubicRegularOpen q hJ).opensRange_ι]
    change (schemeComplexPoints.underlying w ∉ (movingCubicDeletedPoints q hJ)ᶜ) ↔ _
    rw [mem_compl_iff,not_not]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i, (schemeComplexPoints_underlying_injective (X q)) hi⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,rfl⟩
  rw [hEq]
  exact finite_range _

#print axioms movingCubicRegularOver_smooth
#print axioms movingCubicRegularPointHomeomorph
#print axioms movingCubicRegularInclusion_points_compl_finite

end
end MumfordUpstream.CubicAmbientTopology
