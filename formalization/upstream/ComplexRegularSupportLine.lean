import MumfordUpstream.FieldConstantSheafOrientation
import MumfordUpstream.ComplexRelativeSupportSheaf
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.ClosedPushforwardExactness

/-! The degree-two complex support sheaf of a closed smooth complex
divisor is its constant sheaf with the specified normal orientation. -/

namespace MumfordUpstream.ComplexRegularSupportLine

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MumfordUpstream.FieldConstantSheafOrientation
open MumfordUpstream.ComplexNormalChartCohomology MumfordUpstream.ComplexRelativeSupportSheaf
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cycles
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.ClosedPushforwardExactness.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.LocalStalkQuasiIso.Constructions
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev C := ModuleCat.{0} ℂ
private abbrev Q := ModuleCat.of ℂ ℂ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev S (X : TopCat.{0}) (x : X) := TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C x

local instance complexSupportHasSheafify (X : TopCat.{0}) : HasSheafify (J X) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

variable {X D : TopCat.{0}} [MetrizableSpace X] (i : D ⟶ X)
  (hi : Topology.IsClosedEmbedding i) (U : Opens X) (hU : (U : Set X) = (Set.range i)ᶜ)

private abbrev P := relativeCohomologyPresheaf Q X (U : Set X) 2
private abbrev K := (supportedSingularSheafComplex Q X U).homology 2
private abbrev F := (TopCat.Sheaf.pushforward C i).obj (fieldConstantSheaf ℂ D)
private abbrev e := relativeToSingularSupportedCohomology X U 2
private abbrev u := toSheafify (J X) (P U)

variable (θ : (P U).obj (op ⊤))

/-- The sheaf morphism defined by the actual global relative class in
degree two, with its value on the constant section 1 fixed. -/
def regularComplexOrientationMap : fieldConstantSheaf ℂ X ⟶ K U :=
  sectionConstantMap ℂ (K U) ((e U).hom.hom.app (op ⊤) ((u U).app (op ⊤) θ))

theorem regularComplexOrientationMap_germ (x : X) :
    (S X x).map (regularComplexOrientationMap U θ) ((constantStalkIso ℂ x).hom 1) =
      (S X x).map (e U).hom
        ((TopCat.Presheaf.stalkFunctor C x).map (u U) ((P U).germ ⊤ x (by trivial) θ)) := by
  let t := (u U).app (op ⊤) θ
  let m := (e U).hom
  let s := m.hom.app (op ⊤) t
  have h₁ := sectionConstantMap_stalk_one ℂ (K U) s x
  have h₂ := TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x (by trivial) m.hom t
  have h₃ := TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x (by trivial) (u U) θ
  exact h₁.trans (h₂.symm.trans (congrArg ((S X x).map m) h₃.symm))

include hU in
private def positiveStalkIso (y : D) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ImmersionNormalPair E ℂ i y) : Q ≅ (S X (i y)).obj (K U) := by
  let s := TopCat.Presheaf.stalkFunctor C (i y)
  let r := s.map (u U)
  let hr : IsIso r :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := X) (i y) C (P U)
  have hG : IsIso ((P U).germ N.openNeighborhood (i y) N.point_mem_neighborhood) := by
    change IsIso ((relativeCohomologyPresheaf Q X (U : Set X) 2).germ
      N.openNeighborhood (i y) N.point_mem_neighborhood)
    rw [hU]
    exact normalChartComplexRelativeGerm_isIso N 2
  let j : relativeSingularCohomology Q (TopCat.of ℂ) ({0}ᶜ : Set ℂ) 2 ≅
      (P U).obj (op N.openNeighborhood) := by
    change relativeSingularCohomology Q (TopCat.of ℂ) ({0}ᶜ : Set ℂ) 2 ≅
      (relativeCohomologyPresheaf Q X (U : Set X) 2).obj (op N.openNeighborhood)
    rw [hU]
    exact @asIso _ _ _ _ (N.normalCohomologyMap Q 2) (normalChartComplexRelativePullback_isIso N 2)
  exact complexPlaneNormalLineIso ≪≫ j ≪≫ (@asIso _ _ _ _ _ hG) ≪≫
    (@asIso _ _ _ _ r hr) ≪≫ (S X (i y)).mapIso (e U)

variable (N : ∀ y : D, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
    Nonempty (ImmersionNormalPair E ℂ i y))
  (hθ : ∀ y : D, (P U).germ ⊤ (i y) (by trivial) θ ≠ 0)

include hi hU N hθ in
private theorem regularComplexOrientationQuotients (x : X) :
    (IsIso ((S X x).map (fieldConstantRestriction ℂ i)) ∧
      IsIso ((S X x).map (regularComplexOrientationMap U θ))) ∨
      (IsZero ((S X x).obj (F i)) ∧ IsZero ((S X x).obj (K U))) := by
  by_cases h : x ∈ Set.range i
  · obtain ⟨y,rfl⟩ := h
    obtain ⟨E,_,_,⟨Q₀⟩⟩ := N y
    refine Or.inl ⟨fieldConstantRestriction_stalk_isIso ℂ i hi.isEmbedding.isInducing y,?_⟩
    let s := (e U).hom.hom.app (op ⊤) ((u U).app (op ⊤) θ)
    let b := (S X (i y)).map (e U).hom
    let a := (TopCat.Presheaf.stalkFunctor C (i y)).map (u U)
    let : IsIso a := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := X) (i y) C (P U)
    have hz : (K U).presheaf.germ ⊤ (i y) (by trivial) s ≠ 0 := by
      intro hz
      have he := sectionConstantMap_stalk_one ℂ (K U) s (i y)
      have hc := (regularComplexOrientationMap_germ U θ (i y)).symm.trans (he.trans hz)
      have ha₀ : a 0 = 0 := a.hom.map_zero
      have hbzero : b 0 = 0 := b.hom.map_zero
      have hb₀ : b (a ((P U).germ ⊤ (i y) (by trivial) θ)) =
          b (a 0) := hc.trans ((congrArg b ha₀).trans hbzero).symm
      exact hθ y ((ConcreteCategory.bijective_of_isIso a).1 ((ConcreteCategory.bijective_of_isIso b).1 hb₀))
    exact sectionConstantMap_stalk_isIso ℂ (K U) s (i y) (positiveStalkIso i U hU y Q₀).symm hz
  · have hx : x ∈ U := by
      change x ∈ (U : Set X)
      rw [hU]
      exact h
    exact Or.inr ⟨closedPushforwardSheaf_stalk_isZero i hi _ _ h,
      supportedSingularSheaf_cohomologySheaf_stalk_isZero_of_mem Q U x hx 2⟩

include hi hU N hθ in
/-- The actual closed direct image of the complex constants maps
isomorphically to the supported cohomology using the chosen normal class. -/
def regularComplexOrientationLineIso_of_normalCharts : F i ≅ K U :=
  moduleSheafLocalQuotientIso (fieldConstantRestriction ℂ i) (regularComplexOrientationMap U θ)
    (regularComplexOrientationQuotients i hi U hU θ N hθ)

include hi hU N hθ in
theorem regularComplexOrientationLineIso_of_normalCharts_comm :
    fieldConstantRestriction ℂ i ≫ (regularComplexOrientationLineIso_of_normalCharts i hi U hU θ N hθ).hom =
      regularComplexOrientationMap U θ :=
  moduleSheafLocalQuotientIso_comm _ _ _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

include hi hU in
def regularComplexOrientationLineIso (N₀ : ∀ y : D, Nonempty (ImmersionNormalPair E ℂ i y))
    (hθ₀ : ∀ y : D, (P U).germ ⊤ (i y) (by trivial) θ ≠ 0) : F i ≅ K U :=
  regularComplexOrientationLineIso_of_normalCharts i hi U hU θ
    (fun y => ⟨E,inferInstance,inferInstance,N₀ y⟩) hθ₀

include hi hU in
theorem regularComplexOrientationLineIso_comm (N₀ : ∀ y : D, Nonempty (ImmersionNormalPair E ℂ i y))
    (hθ₀ : ∀ y : D, (P U).germ ⊤ (i y) (by trivial) θ ≠ 0) :
    fieldConstantRestriction ℂ i ≫ (regularComplexOrientationLineIso i hi U hU θ N₀ hθ₀).hom =
      regularComplexOrientationMap U θ :=
  regularComplexOrientationLineIso_of_normalCharts_comm i hi U hU θ
    (fun y => ⟨E,inferInstance,inferInstance,N₀ y⟩) hθ₀

#print axioms regularComplexOrientationMap_germ
#print axioms regularComplexOrientationLineIso_comm

end
end MumfordUpstream.ComplexRegularSupportLine
