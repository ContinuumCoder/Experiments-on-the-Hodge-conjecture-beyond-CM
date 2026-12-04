import MumfordUpstream.CurveHilbertCoverCompactification
import MumfordUpstream.CurveSurfaceHilbertFamily
import OAI.AlgebraicGeometry.CycleClass.Geometric.StratumClosure
import OAI.AlgebraicGeometry.Foundations.Scheme.OpenFunctionField
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.FiberPolynomialBaseChange

/-! The native polynomial of a relative Hilbert family supplies uniform
support dimension bounds. The two classical dimension theorems are
explicit uniform inputs. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.CycleClass.Geometric
open Mumford.Betti
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.FiberPolynomialBaseChange.Core
open scoped Polynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

/-- All irreducible closed supports have bounded transcendence degree
over the actual base field. -/
def SupportsDimensionLE {K : Type} [Field K] {X : Scheme}
    (f : X ⟶ Spec (.of K)) (n : ℕ) : Prop :=
  ∀ Z : IrreducibleCloseds X, SupportDimension.supportTranscendenceDimension Z f ≤ n

/-- The degree theorem for the Hilbert polynomial of a projective
scheme over a field (EGA IV₂, Proposition 5.3.1). -/
structure ClassicalProjectiveHilbertDimension : Prop where
  bound : ∀ {K : Type} [Field K] {X : Scheme} {n : ℕ}
    (e : X ⟶ Proj (Hilbert.Polynomial.GradedHilbert.grading K n)) [IsClosedImmersion e]
    (P : Polynomial ℚ), Hilbert.Polynomial.GradedHilbert.HasHilbertPolynomial
      (ChartHomogeneousIdeal.GradedHilbert.homogeneousIdealOfSheaf e.ker).toIdeal P →
      SupportsDimensionLE (e ≫ Has.Core.projectiveSpaceMap K n) P.natDegree
  integral : ∀ {K : Type} [Field K] {X : Scheme} [IsIntegral X] {n : ℕ}
    (e : X ⟶ Proj (Hilbert.Polynomial.GradedHilbert.grading K n)) [IsClosedImmersion e]
    (P : Polynomial ℚ), Hilbert.Polynomial.GradedHilbert.HasHilbertPolynomial
      (ChartHomogeneousIdeal.GradedHilbert.homogeneousIdealOfSheaf e.ker).toIdeal P →
      TranscendenceDimension.schemeTranscendenceDimension (e ≫ Has.Core.projectiveSpaceMap K n) =
        P.natDegree

/-- The dimension formula for a flat finite-type morphism over an
integral base. The fibre bound uses actual Cartesian field fibres
(Stacks Project, Tag 02JS). -/
def ClassicalFlatFamilySupportDimension : Prop :=
  ∀ {K : Type} [Field K] {X Y : Scheme} [IsIntegral Y]
    (f : X ⟶ Y) (g : Y ⟶ Spec (.of K)) [LocallyOfFiniteType g]
    (m n : ℕ), Flat f → LocallyOfFiniteType f →
    TranscendenceDimension.schemeTranscendenceDimension g ≤ m →
    (∀ (L : Type) [Field L] (a : Spec (.of L) ⟶ Y),
      ∃ (Z : Scheme) (i : Z ⟶ X) (p : Z ⟶ Spec (.of L)),
        IsPullback p i a f ∧ SupportsDimensionLE p n) →
    SupportsDimensionLE (f ≫ g) (m + n)

variable {S : Scheme.{0}} {X : Over S} {B : Has.Core.ProjectivePresentation X}
  {P : Polynomial ℚ}

/-- The universal Hilbert polynomial is unchanged on the actual
multisection family. -/
theorem hilbertMultisectionFamily_hilbertPolynomial
    {X : Over (Spec (.of ℂ[X]))} {B : Has.Core.ProjectivePresentation X}
    (H : ProjectiveHilbertFamily B P) (G : H.Components)
    (R : IrreducibleCloseds (OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint.reducedSupportScheme
      (H.componentSupport G))) (V : (Spec (.of ℂ[X])).Opens) :
    Has.Core.HasFiberHilbertPolynomial B (hilbertMultisectionFamily H G R V) P := by
  rw [hilbertMultisectionFamily_pullback_universal]
  exact hasFiberHilbertPolynomial_pullback B _ H.universal P H.universal_hilbertPolynomial

/-- A literal field-valued pullback of the family has the support bound
given by the same polynomial, with its own structure map. -/
theorem hilbertFamilyBaseChange_supportDimensionLE
    (degree : ClassicalProjectiveHilbertDimension) {T : Over S}
    (I : Hilbert.Functor.Family X T) (hP : Has.Core.HasFiberHilbertPolynomial B I P)
    {K : Type} [Field K] (a : Spec (.of K) ⟶ S) (u : Over.mk a ⟶ T) :
    SupportsDimensionLE (Hilbert.Functor.familyProjection X
      (Hilbert.Functor.pullbackFamily X u I).val) P.natDegree := by
  obtain ⟨q,e,_,he,_,hOver,hPoly⟩ :=
    hasFiberHilbertPolynomial_at B I P hP K u.left a u.w
  let : IsClosedImmersion e := he
  exact hOver ▸ degree.bound e P hPoly

/-- A field-valued integral anchor computes the degree of the universal
polynomial by its actual transcendence dimension. -/
theorem hilbertFamilyBaseChange_integral_dimension
    (degree : ClassicalProjectiveHilbertDimension) {T : Over S}
    (I : Hilbert.Functor.Family X T) (hP : Has.Core.HasFiberHilbertPolynomial B I P)
    {K : Type} [Field K] (a : Spec (.of K) ⟶ S) (u : Over.mk a ⟶ T)
    [IsIntegral (Hilbert.Functor.pullbackFamily X u I).val.subscheme] :
    TranscendenceDimension.schemeTranscendenceDimension (Hilbert.Functor.familyProjection X
      (Hilbert.Functor.pullbackFamily X u I).val) = P.natDegree := by
  obtain ⟨q,e,_,he,_,hOver,hPoly⟩ :=
    hasFiberHilbertPolynomial_at B I P hP K u.left a u.w
  let : IsClosedImmersion e := he
  let : IsIntegral (Hilbert.Functor.pullbackFamily X (Over.homMk u.left u.w) I).val.subscheme := by
    rw [show (Over.homMk u.left u.w : Over.mk a ⟶ T) = u from Over.OverMorphism.ext rfl]
    infer_instance
  exact hOver ▸ degree.integral e P hPoly

/-- The relative dimension bound uses the native family projection and
native scheme-theoretic fibres after arbitrary field base change. -/
theorem hilbertFamily_total_supportDimensionLE
    (degree : ClassicalProjectiveHilbertDimension) (total : ClassicalFlatFamilySupportDimension)
    {T : Over S} [IsIntegral T.left] (I : Hilbert.Functor.Family X T)
    (hP : Has.Core.HasFiberHilbertPolynomial B I P) {K : Type} [Field K]
    (g : T.left ⟶ Spec (.of K)) [LocallyOfFiniteType g] (m : ℕ)
    (hm : TranscendenceDimension.schemeTranscendenceDimension g ≤ m) :
    SupportsDimensionLE (Hilbert.Functor.familyProjection X I.val ≫ g) (m + P.natDegree) := by
  let f := Hilbert.Functor.familyProjection X I.val
  let : LocallyOfFinitePresentation f := I.property.2.2
  apply total f g m P.natDegree I.property.1 inferInstance hm
  intro L _ a
  let u : Over.mk (a ≫ T.hom) ⟶ T := Over.homMk a rfl
  let J := Hilbert.Functor.pullbackFamily X u I
  refine ⟨J.val.subscheme,Hilbert.Functor.familyMap X u I.val,
    Hilbert.Functor.familyProjection X J.val,Hilbert.Functor.family_isPullback X u I.val,?_⟩
  exact hilbertFamilyBaseChange_supportDimensionLE degree I hP (a ≫ T.hom) u

private theorem integralFamily_dimension_congr {K : Type} [Field K]
    {a : Spec (.of K) ⟶ S} {I J : Hilbert.Functor.Family X (Over.mk a)}
    [IsIntegral I.val.subscheme] [IsIntegral J.val.subscheme] (h : I = J) :
    TranscendenceDimension.schemeTranscendenceDimension (Hilbert.Functor.familyProjection X I.val) =
      TranscendenceDimension.schemeTranscendenceDimension (Hilbert.Functor.familyProjection X J.val) := by
  subst J
  rfl

/-- The Hilbert point supplied by a reduced cycle support reads the
dimension of that same support in the degree of its polynomial. -/
theorem hilbertFamilyOfCycleSupport_natDegree
    (degree : ClassicalProjectiveHilbertDimension) (b : Spec (.of ℂ) ⟶ S)
    {F : Variety} (e : F.carrier ≅ Hilbert.Functor.ambient X (Over.mk b))
    (he : e.hom ≫ Hilbert.Functor.ambientProjection X (Over.mk b) = F.structureMap)
    {k : ℕ} (D : DimensionCycleSupport F k)
    (hP : Has.Core.HasFiberHilbertPolynomial B (hilbertFamilyOfCycleSupport b e he D) P) :
    P.natDegree = TranscendenceDimension.schemeTranscendenceDimension D.structureMap := by
  let I := hilbertFamilyOfCycleSupport b e he D
  let q := Hilbert.Functor.familyProjection X I.val
  obtain ⟨i,hi⟩ := hilbertFamilyOfCycleSupport_closedSupport b e he D
  let : Nonempty I.val.subscheme := ⟨i.hom (genericPoint D.scheme)⟩
  let : IsIntegral I.val.subscheme := isIntegral_of_isOpenImmersion i.inv
  have hw : i.hom ≫ q = D.structureMap := by
    change i.hom ≫ I.val.subschemeι ≫ Hilbert.Functor.ambientProjection X (Over.mk b) = _
    rw [← Category.assoc, hi, Category.assoc, he]
    rfl
  let u : Over.mk b ⟶ Over.mk b := 𝟙 _
  have hid : Hilbert.Functor.pullbackFamily X u I = I := Hilbert.Functor.pullbackFamily_id X I
  let : IsIntegral (Hilbert.Functor.pullbackFamily X u I).val.subscheme := by
    rw [hid]
    infer_instance
  have h := (integralFamily_dimension_congr hid.symm).trans
    (hilbertFamilyBaseChange_integral_dimension degree I hP b u)
  exact h.symm.trans ((OpenFunctionField.schemeTranscendenceDimension_openImmersion i.hom q).symm.trans
    (congrArg (fun r => TranscendenceDimension.schemeTranscendenceDimension r) hw))

/-- The dimensions of closures of points are unchanged by a
quasi-compact immersion, computed over the same base field. -/
theorem supportDimension_imagePoint
    {K : Type} [Field K] {X Z : Scheme} (i : Z ⟶ X) [QuasiCompact i] [IsImmersion i]
    (f : X ⟶ Spec (.of K)) (z : Z) :
    SupportDimension.supportTranscendenceDimension (irreducibleSetEquivPoints.symm (i z)) f =
      SupportDimension.supportTranscendenceDimension (irreducibleSetEquivPoints.symm z) (i ≫ f) := by
  let W := irreducibleSetEquivPoints.symm z
  let j := reducedSupportι W ≫ i
  have hq : QuasiCompact j := inferInstanceAs (QuasiCompact (reducedSupportι W ≫ i))
  let : QuasiCompact j := hq
  let : IsImmersion j := inferInstanceAs (IsImmersion (reducedSupportι W ≫ i))
  have h : StratumClosure.integralImageClosure j = irreducibleSetEquivPoints.symm (i z) := by
    apply SetLike.coe_injective
    change closure (Set.range (i ∘ reducedSupportι W)) = closure {i z}
    rw [Set.range_comp,range_reducedSupportι]
    change closure (i '' closure {z}) = closure {i z}
    rw [closure_image_closure i.continuous,Set.image_singleton]
  rw [← h, ← StratumClosure.schemeTranscendenceDimension_eq_imageClosure j f]
  change TranscendenceDimension.schemeTranscendenceDimension ((reducedSupportι W ≫ i) ≫ f) =
    TranscendenceDimension.schemeTranscendenceDimension (reducedSupportι W ≫ i ≫ f)
  rw [Category.assoc]

/-- A bound transfers across an isomorphism over the actual field. -/
theorem supportsDimensionLE_of_iso {K : Type} [Field K] {X Z : Scheme} (i : Z ≅ X)
    (f : X ⟶ Spec (.of K)) (n : ℕ) (h : SupportsDimensionLE (i.hom ≫ f) n) :
    SupportsDimensionLE f n := by
  intro W
  let x := irreducibleSetEquivPoints W
  let z := i.inv x
  have hz : i.hom z = x := congrArg (fun f : X ⟶ X => f x) i.inv_hom_id
  have hW : irreducibleSetEquivPoints.symm (i.hom z) = W := by
    rw [hz]
    exact irreducibleSetEquivPoints.symm_apply_apply W
  rw [← hW, supportDimension_imagePoint i.hom f z]
  exact h _

/-- The bound on supports is preserved by pulling back along an
isomorphism of the underlying schemes. -/
theorem supportsDimensionLE_pullback_iso {K : Type} [Field K] {X Z : Scheme} (i : Z ≅ X)
    (f : X ⟶ Spec (.of K)) (n : ℕ) (h : SupportsDimensionLE f n) :
    SupportsDimensionLE (i.hom ≫ f) n := by
  intro W
  let z := irreducibleSetEquivPoints W
  have hz : irreducibleSetEquivPoints.symm z = W := irreducibleSetEquivPoints.symm_apply_apply W
  rw [← hz, ← supportDimension_imagePoint i.hom f z]
  exact h _

#print axioms hilbertFamilyBaseChange_supportDimensionLE
#print axioms hilbertFamilyBaseChange_integral_dimension
#print axioms hilbertFamily_total_supportDimensionLE
#print axioms hilbertFamilyOfCycleSupport_natDegree
#print axioms supportDimension_imagePoint

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
