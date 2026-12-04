import MumfordUpstream.CubicSaitoCertifiedLine
import MumfordUpstream.CubicMovingRegularSign
import MumfordUpstream.CubicAlgebraicInteriorCohomology
import MumfordUpstream.GaussianFixedTateQuotient

/-! Deligne's weight-four Hodge structure on a smooth open and the
restriction of Saito's pure intersection Hodge structure. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.DeligneIntersectionComplex Mumford.LerayFiberRestriction
open SaitoProjectiveAnalyticIHVariation CubicAmbientTopology CubicAlgebraicDivisorGlobal
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev CS := Over (Spec (.of ℂ))
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev topo := schemeComplexPointsFunctor.obj
private abbrev H4 (X : CS) := Basic.singularCohomology Q (topo X) 4

private abbrev res {X Y : CS} (f : X ⟶ Y) : H4 Y →ₗ[ℚ] H4 X :=
  (Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map f) 4).hom

/-- The bottom weight in degree four, with its pure rational Hodge
structure. Deligne's theorem is used only on smooth varieties. -/
structure WeightFourReadout (X : CS) where
  weight : Submodule ℚ (H4 X)
  pureStructure : Pure weight 4

abbrev WeightFourReadout.hodgeClasses {X : CS} (H : WeightFourReadout X) :=
  (H.pureStructure.hodgeClasses 2).map H.weight.subtype

/-- Functoriality of Deligne's mixed Hodge structure and the splitting
of a surjection of polarizable pure Hodge structures. The latter is
applied to the image of compact cohomology in the lowest weight. -/
structure DeligneSmoothWeightFour where
  readout : CS → Type
  model : ∀ X, readout X → WeightFourReadout X
  smooth : ∀ X, Smooth X.hom → LocallyOfFiniteType X.hom → readout X
  functorial : ∀ {X Y : CS} (a : readout X) (b : readout Y) (f : X ⟶ Y),
    ((model Y b).hodgeClasses).map (res f) ≤ (model X a).hodgeClasses
  compactLift : ∀ (W : Variety) {U : CS} (a : readout U)
    (j : U ⟶ W.toOver), (res j).range ⊓ (model U a).hodgeClasses ≤
      (W.rationalHodgeClasses 2).map (res j)

private def markedRegular {M : Type} [TopologicalSpace M] [T2Space M]
    (X : Set M) {r : ℕ} (p : Fin r → M) : Opens (TopCat.of X) :=
  ⟨((Subtype.val : X → M) ⁻¹' range p)ᶜ,
    ((finite_range p).isClosed.preimage continuous_subtype_val).isOpen_compl⟩

/-- The morphism from the middle extension to direct image of the
constant object on the smooth open is a morphism of mixed Hodge
structures. Its rational realization is the canonical restriction
from the Deligne truncation. The topological and algebraic regular
open are identified by the two commuting point maps. -/
def SaitoProjectiveIntersectionRestriction
    (H : AbsoluteIntersectionHodgeReadout) (D : DeligneSmoothWeightFour) : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin 5 → ℂ) M]
    (A : ProjectiveAlgebraicAtlas M 5) (X : Set M) {r : ℕ} (p : Fin r → M)
    {Z U : CS} (k : Z ⟶ A.algebraic) (j : U ⟶ Z),
    IsClosedImmersion k.left → IsIntegral Z.left → IsOpenImmersion j.left →
    Smooth U.hom → LocallyOfFiniteType U.hom →
    (e : X ≃ₜ topo Z) → (v : markedRegular X p ≃ₜ topo U) →
    (∀ x : X, schemeComplexPoints.map k (e x) = A.points x.val) →
    (∀ x : markedRegular X p, schemeComplexPoints.map j (v x) = e x.val) →
    ∀ [LocallyPathConnectedSpace ((Opens.toTopCat (TopCat.of X)).obj (markedRegular X p))]
      [StronglyLocallyContractibleSpace ((Opens.toTopCat (TopCat.of X)).obj (markedRegular X p))]
      [MetrizableSpace ((Opens.toTopCat (TopCat.of X)).obj (markedRegular X p))]
      (I : InjectiveResolution (constantRationalSheaf (TopCat.of (markedRegular X p)))) (s : X)
      (a : D.readout U),
      ((H A X p).hodgeClasses 2).map
        ((firstStepToBetti (markedRegular X p).inclusion' I 4 s ≫
          Functor.singularCohomologyPullback Q (TopCat.isoOfHomeo v).inv 4).hom) ≤
        (D.model U a).hodgeClasses

namespace CubicAmbientTopology

open CubicAlgebraicAmbient CubicAmbientSeparation

variable (q : CubicPlaneParameter)
variable (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
  range (movingSectionAmbientPoint q.rows q.2))

theorem cubicAlgebraicRegularBetti_hodgeClasses_map
    (H : AbsoluteIntersectionHodgeReadout) (D : DeligneSmoothWeightFour)
    (saito : SaitoProjectiveIntersectionRestriction H D)
    (hZ : IsIntegral (cubicFamilyAlgebraicOver (coefficients q.rows q.2)).left)
    (a : D.readout (movingCubicRegularOver q hJ)) :
    ((cubicFamilyHodgeOfSaito H q).hodgeClasses 2).map (cubicIH4ToAlgebraicRegularBetti q hJ).hom ≤
      (D.model _ a).hodgeClasses := by
  letI : T2Space CompactAmbient := compactAmbient_t2Space
  letI : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  letI : StronglyLocallyContractibleSpace (cubicFamilyRegularTop q) :=
    cubicFamilyRegular_stronglyLocallyContractible q (le_of_eq hJ)
  letI : LocallyPathConnectedSpace (cubicFamilyRegularTop q) := inferInstance
  let A := coefficients q.rows q.2
  let k := cubicFamilyAlgebraicInclusion A
  let j := movingCubicRegularInclusion q hJ
  let e := movingCubicPointHomeomorph A
  let v := movingCubicRegularPointHomeomorph q hJ
  let U₀ := markedRegular (cubicAnalyticLocus A) (movingSectionAmbientPoint q.rows q.2)
  let U₁ := (Opens.toTopCat (TopCat.of (cubicAnalyticLocus A))).obj U₀
  let hPath : LocallyPathConnectedSpace (cubicFamilyRegularTop q) := inferInstance
  let hStrong : StronglyLocallyContractibleSpace (cubicFamilyRegularTop q) := inferInstance
  let hMetric : MetrizableSpace (cubicFamilyRegularTop q) := by
    change MetrizableSpace (cubicFamilyOpen q)
    infer_instance
  let : LocallyPathConnectedSpace U₁ := hPath
  let : StronglyLocallyContractibleSpace U₁ := hStrong
  let : MetrizableSpace U₁ := hMetric
  let I := injectiveResolution (constantRationalSheaf (cubicFamilyRegularTop q))
  let s := cubicFamilySingularFibrePoint q hJ 0
  exact saito cubicAmbientProjectiveAlgebraicAtlas _ _ k j inferInstance hZ inferInstance
    (movingCubicRegularOver_smooth q hJ) inferInstance e v
    (movingCubicPointHomeomorph_inclusion A) (movingCubicRegularPointHomeomorph_inclusion q hJ) I s a

#print axioms cubicAlgebraicRegularBetti_hodgeClasses_map

end CubicAmbientTopology
end
end MumfordUpstream
