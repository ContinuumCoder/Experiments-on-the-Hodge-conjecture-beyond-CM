import MumfordUpstream.CubicMovingRegularScheme
import MumfordUpstream.CubicFamilyRegularAmbient
import MumfordUpstream.CubicAlgebraicProper
import MumfordUpstream.CubicAlgebraicFormsModel
import MumfordUpstream.CubicCompactAmbientPointHomeomorph
import MumfordUpstream.CubicFamilyAlgebraicAnalytic
import MumfordUpstream.CubicWitnessModificationSmooth

/-! The actual algebraic ambient scheme punctured at the two marked
points and its closed regular cubic divisor. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAlgebraicAmbient MumfordUpstream.CubicAlgebraicFormsModel
open MumfordUpstream.CubicAlgebraicBaseProjection MumfordUpstream.CubicAlgebraicDivisorGlobal
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CubicWitnessFiniteAffineAmbient
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.PiExponent.ProjectiveLine (structureMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev A := compactAmbientSchemeOver
private abbrev C (q : CubicPlaneParameter) := coefficients q.rows q.2
private abbrev X (q : CubicPlaneParameter) := cubicFamilyAlgebraicOver (C q)
private abbrev d (q : CubicPlaneParameter) := cubicDivisorToAmbient (C q)
private abbrev p (q : CubicPlaneParameter) := movingSectionAmbientPoint q.rows q.2

private theorem ambientStructure_proper : IsProper A.hom :=
  inferInstanceAs (IsProper (cubicAmbientProjection ≫ structureMap ℂ))

private theorem underlying_isClosed (x : schemeComplexPoints A) : IsClosed {schemeComplexPoints.underlying x} := by
  let : IsProper A.hom := ambientStructure_proper
  let : IsProper (x.left ≫ A.hom) := x.w.symm ▸ (inferInstance : IsProper (𝟙 _))
  let : IsProper x.left := IsProper.of_comp x.left A.hom
  have hClosed : IsClosed (x.left '' (univ : Set (Spec (.of ℂ)))) := x.left.isClosedMap _ isClosed_univ
  have hRange : x.left '' (univ : Set (Spec (.of ℂ))) = {schemeComplexPoints.underlying x} := by
    ext z
    constructor
    · rintro ⟨u,_,rfl⟩
      have h (x y : (Spec (.of ℂ) : Scheme)) : x = y := Subsingleton.elim _ _
      rw [h u schemeComplexPoints.basePoint]
      rfl
    · rintro rfl
      exact ⟨schemeComplexPoints.basePoint,mem_univ _,rfl⟩
  rwa [hRange] at hClosed

def movingAmbientDeletedPoints (q : CubicPlaneParameter) : Set A.left :=
  range (fun j : Fin 2 => schemeComplexPoints.underlying (compactAmbientPointHomeomorph (p q j)))

private theorem movingAmbientDeletedPoints_closed (q : CubicPlaneParameter) : IsClosed (movingAmbientDeletedPoints q) := by
  let f (j : Fin 2) := schemeComplexPoints.underlying (compactAmbientPointHomeomorph (p q j))
  have hf : range f = ⋃ j : Fin 2, {f j} := by ext x; simp [Set.mem_range,eq_comm]
  change IsClosed (range f)
  rw [hf]
  exact isClosed_iUnion_of_finite (fun i => underlying_isClosed _)

/-- The common projective bundle punctured at the two marked cubic points. -/
def movingRegularAmbientOpen (q : CubicPlaneParameter) : A.left.Opens :=
  ⟨(movingAmbientDeletedPoints q)ᶜ,(movingAmbientDeletedPoints_closed q).isOpen_compl⟩

def movingRegularAmbientOver (q : CubicPlaneParameter) : Over (Spec (.of ℂ)) :=
  Over.mk ((movingRegularAmbientOpen q).ι ≫ A.hom)

def movingRegularAmbientInclusion (q : CubicPlaneParameter) : movingRegularAmbientOver q ⟶ A :=
  Over.homMk (movingRegularAmbientOpen q).ι rfl

instance movingRegularAmbientInclusion_open (q : CubicPlaneParameter) : IsOpenImmersion (movingRegularAmbientInclusion q).left :=
  inferInstanceAs (IsOpenImmersion (movingRegularAmbientOpen q).ι)

instance movingRegularAmbientOver_smooth (q : CubicPlaneParameter) : Smooth (movingRegularAmbientOver q).hom := by
  let : Smooth cubicAmbientToComplex := cubicAmbientToComplex_smooth
  change Smooth ((movingRegularAmbientOpen q).ι ≫ A.hom)
  rw [show A.hom = cubicAmbientToComplex from cubicAmbient_structure_eq.symm]
  infer_instance

theorem movingRegularAmbientOver_nonempty (q : CubicPlaneParameter) : Nonempty (movingRegularAmbientOver q).left := by
  let : IsIntegral A.left := cubicAmbientScheme_isIntegral
  let P (j : Fin 2) := compactAmbientPointHomeomorph (p q j)
  have hη : genericPoint A.left ∉ movingAmbientDeletedPoints q := by
    rintro ⟨i,hi⟩
    have h₁ (j : Fin 2) : schemeComplexPoints.underlying (P j) = schemeComplexPoints.underlying (P i) := by
      apply mem_singleton_iff.mp
      apply (genericPoint_specializes (schemeComplexPoints.underlying (P j))).mem_closed (underlying_isClosed (P i))
      exact mem_singleton_iff.mpr hi.symm
    have h₂ : schemeComplexPoints.underlying (P 0) = schemeComplexPoints.underlying (P 1) := (h₁ 0).trans (h₁ 1).symm
    exact movingSectionAmbientPoints_ne q (compactAmbientPointHomeomorph.injective
      ((schemeComplexPoints_underlying_injective A) h₂))
  change Nonempty (movingRegularAmbientOpen q)
  exact ⟨⟨genericPoint A.left,hη⟩⟩

variable (q : CubicPlaneParameter)
  (hJ : cubicProjectiveJacobianLocus (C q) = range (p q))

theorem movingRegularAmbientOpen_preimage : (d q) ⁻¹ᵁ (movingRegularAmbientOpen q) = movingCubicRegularOpen q hJ := by
  ext x
  change d q x ∉ movingAmbientDeletedPoints q ↔ x ∉ movingCubicDeletedPoints q hJ
  apply not_congr
  have hPt (j : Fin 2) : d q (schemeComplexPoints.underlying
      (movingCubicPointHomeomorph (C q) (cubicFamilySingularFibrePoint q hJ j))) =
        schemeComplexPoints.underlying (compactAmbientPointHomeomorph (p q j)) := by
    exact congrArg schemeComplexPoints.underlying (movingCubicPointHomeomorph_inclusion (C q)
      (cubicFamilySingularFibrePoint q hJ j))
  constructor
  · rintro ⟨j,e⟩
    exact ⟨j,(d q).isClosedEmbedding.injective ((hPt j).trans e)⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j,(hPt j).symm⟩

private def pullbackRegularOver : Over (Spec (.of ℂ)) :=
  Over.mk (((d q) ⁻¹ᵁ (movingRegularAmbientOpen q)).ι ≫ (X q).hom)

private def regularOverIso : movingCubicRegularOver q hJ ≅ pullbackRegularOver q :=
  eqToIso (congrArg (fun U : (X q).left.Opens => Over.mk (U.ι ≫ (X q).hom))
    (movingRegularAmbientOpen_preimage q hJ).symm)

private theorem regularOpenTransport_inclusion {U V : (X q).left.Opens} (h : U = V) :
    (eqToIso (congrArg (fun W : (X q).left.Opens => Over.mk (W.ι ≫ (X q).hom)) h)).hom.left ≫ V.ι = U.ι := by
  subst V
  simp

private def pullbackDivisorInclusion : pullbackRegularOver q ⟶ movingRegularAmbientOver q :=
  Over.homMk (d q ∣_ movingRegularAmbientOpen q) (by
    change (d q ∣_ movingRegularAmbientOpen q) ≫ (movingRegularAmbientOpen q).ι ≫ A.hom =
      ((d q) ⁻¹ᵁ (movingRegularAmbientOpen q)).ι ≫ (X q).hom
    rw [← Category.assoc,(isPullback_morphismRestrict (d q) (movingRegularAmbientOpen q)).w,Category.assoc]
    exact congrArg (((d q) ⁻¹ᵁ (movingRegularAmbientOpen q)).ι ≫ ·) (Over.w (cubicFamilyAlgebraicInclusion (C q))))

/-- The actual smooth regular cubic is a closed divisor of the punctured
ambient scheme. -/
def movingRegularDivisorInclusion : movingCubicRegularOver q hJ ⟶ movingRegularAmbientOver q :=
  (regularOverIso q hJ).hom ≫ pullbackDivisorInclusion q

instance movingRegularDivisorInclusion_isClosedImmersion : IsClosedImmersion (movingRegularDivisorInclusion q hJ).left := by
  have : IsClosedImmersion (pullbackDivisorInclusion q).left := by
    change IsClosedImmersion (d q ∣_ movingRegularAmbientOpen q)
    exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (isPullback_morphismRestrict (d q) (movingRegularAmbientOpen q)).flip inferInstance
  change IsClosedImmersion ((regularOverIso q hJ).hom.left ≫ (pullbackDivisorInclusion q).left)
  infer_instance

theorem movingRegularDivisorInclusion_square :
    movingRegularDivisorInclusion q hJ ≫ movingRegularAmbientInclusion q =
      movingCubicRegularInclusion q hJ ≫ cubicFamilyAlgebraicInclusion (C q) := by
  let a := movingRegularAmbientOpen q
  have he : (regularOverIso q hJ).hom.left ≫ ((d q) ⁻¹ᵁ a).ι = (movingCubicRegularOpen q hJ).ι := by
    exact regularOpenTransport_inclusion q (movingRegularAmbientOpen_preimage q hJ).symm
  apply Over.OverMorphism.ext
  change (((regularOverIso q hJ).hom.left ≫ (d q ∣_ a)) ≫ a.ι) = (movingCubicRegularOpen q hJ).ι ≫ d q
  rw [Category.assoc,(isPullback_morphismRestrict (d q) a).w,← Category.assoc,he]

private theorem ambientRegular_underlying_iff (z : ambientTop) :
    schemeComplexPoints.underlying (compactAmbientPointHomeomorph z) ∈ movingRegularAmbientOpen q ↔
      z ∈ cubicFamilyAmbientRegular q := by
  change _ ∉ movingAmbientDeletedPoints q ↔ z ∉ range (p q)
  apply not_congr
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j,compactAmbientPointHomeomorph.injective ((schemeComplexPoints_underlying_injective A) h)⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j,rfl⟩

/-- Complex points of the actual punctured ambient scheme recover the
open used for the ordinary relative Betti excision. -/
def movingRegularAmbientPointHomeomorph : cubicFamilyAmbientRegular q ≃ₜ schemeComplexPoints (movingRegularAmbientOver q) := by
  let i := movingRegularAmbientInclusion q
  let S := schemeComplexPoints.underlying ⁻¹' range i.left
  have h (z : ambientTop) : z ∈ cubicFamilyAmbientRegular q ↔ compactAmbientPointHomeomorph z ∈ S := by
    change z ∈ cubicFamilyAmbientRegular q ↔ schemeComplexPoints.underlying (compactAmbientPointHomeomorph z) ∈
      range (movingRegularAmbientOpen q).ι
    rw [← Scheme.Hom.coe_opensRange,(movingRegularAmbientOpen q).opensRange_ι]
    exact (ambientRegular_underlying_iff q z).symm
  exact (compactAmbientPointHomeomorph.subtype h).trans (schemeComplexPoints.openImmersionPointHomeomorph i).symm

theorem movingRegularAmbientPointHomeomorph_toCompact (x : cubicFamilyAmbientRegular q) :
    schemeComplexPoints.map (movingRegularAmbientInclusion q) (movingRegularAmbientPointHomeomorph q x) =
      compactAmbientPointHomeomorph x.val := by
  let i := movingRegularAmbientInclusion q
  let E := schemeComplexPoints.openImmersionPointHomeomorph i
  change schemeComplexPoints.map i (E.symm ⟨compactAmbientPointHomeomorph x.val,_⟩) = _
  rw [← schemeComplexPoints.openImmersionPointHomeomorph_val i,E.apply_symm_apply]

theorem movingRegularDivisorPointHomeomorph_toCompact (x : cubicFamilyOpen q) :
    schemeComplexPoints.map (movingCubicRegularInclusion q hJ) (movingCubicRegularPointHomeomorph q hJ x) =
      movingCubicPointHomeomorph (C q) x.val := by
  let i := movingCubicRegularInclusion q hJ
  let E := schemeComplexPoints.openImmersionPointHomeomorph i
  change schemeComplexPoints.map i (E.symm ⟨movingCubicPointHomeomorph (C q) x.val,_⟩) = _
  rw [← schemeComplexPoints.openImmersionPointHomeomorph_val i,E.apply_symm_apply]

/-- The algebraic immersion agrees with the ordinary regular support
inclusion under the actual complex-point homeomorphisms. -/
theorem movingRegularDivisorInclusion_points (x : cubicFamilyOpen q) :
    schemeComplexPoints.map (movingRegularDivisorInclusion q hJ) (movingCubicRegularPointHomeomorph q hJ x) =
      movingRegularAmbientPointHomeomorph q (cubicFamilyRegularClosedInclusion q x) := by
  apply (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (movingRegularAmbientInclusion q)).injective
  change schemeComplexPoints.map (movingRegularDivisorInclusion q hJ ≫ movingRegularAmbientInclusion q)
      (movingCubicRegularPointHomeomorph q hJ x) = _
  rw [movingRegularDivisorInclusion_square]
  change schemeComplexPoints.map (cubicFamilyAlgebraicInclusion (C q))
    (schemeComplexPoints.map (movingCubicRegularInclusion q hJ) (movingCubicRegularPointHomeomorph q hJ x)) = _
  rw [movingRegularDivisorPointHomeomorph_toCompact,movingCubicPointHomeomorph_inclusion,
    movingRegularAmbientPointHomeomorph_toCompact]
  rfl

#print axioms movingRegularDivisorInclusion_isClosedImmersion
#print axioms movingRegularDivisorInclusion_square
#print axioms movingRegularAmbientPointHomeomorph
#print axioms movingRegularDivisorInclusion_points

end
end MumfordUpstream.CubicAmbientTopology
