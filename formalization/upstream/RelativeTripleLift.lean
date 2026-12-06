import MumfordUpstream.CurveRelativeExcision
import MumfordUpstream.RelativeTripleCohomology
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
import Mathlib.CategoryTheory.Abelian.Basic

/-! The singular cochain sequence of a triple of actual subspaces. -/

namespace MumfordUpstream.RelativeTripleLift

open CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicGeometry.CycleClass.Geometric
open RelativeScalarChains.Cycles RelativeChainD.Cycles RelativeUniversalCoefficientNaturality.Cycles

private abbrev Q := ModuleCat.of ℚ ℚ

/-- Relative cohomological excision for a binary open cover, by duality
with the existing small-chain excision comparison. -/
theorem relativeCoverRestriction_injective (X : TopCat.{0}) (U A : Set X)
    (hU : IsOpen U) (hA : IsOpen A) (hcover : U ∪ A = Set.univ) (n : ℕ) :
    Function.Injective (relativeSingularCohomologyMap Q (subspaceInclusion X U)
      (A := (subspaceInclusion X U) ⁻¹' A) (B := A) (fun _ hx => hx) n) := by
  let f := subspaceInclusion X U
  let hf : Set.MapsTo f (f ⁻¹' A) A := fun _ hx => hx
  let g := HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ f hf) n
  let e := relativeUniversalCoefficientEquiv ℚ X A n
  let : IsIso g := rationalRelativeCoverHomology_isIso X U A hU hA hcover n
  intro x y hxy
  apply e.injective
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := (ConcreteCategory.bijective_of_isIso g).2 z
  have hx := LinearMap.congr_fun (relativeUniversalCoefficientEquiv_naturality ℚ f hf n x) w
  have hy := LinearMap.congr_fun (relativeUniversalCoefficientEquiv_naturality ℚ f hf n y) w
  exact hx.symm.trans ((congrArg (fun a => relativeUniversalCoefficientEquiv ℚ
    (TopCat.of U) (f ⁻¹' A) n a w) hxy).trans hy)

/-- A relative class extends its complementary open from `A` to `B`
if its restriction vanishes on a neighbourhood of `B \ A`. -/
theorem relativeClass_lift_of_open (X : TopCat.{0}) {A B U : Set X}
    (hAB : A ⊆ B) (hA : IsOpen A) (hU : IsOpen U) (hcover : B ⊆ U ∪ A)
    (n : ℕ) (x : relativeSingularCohomology Q X A n)
    (hx : relativeSingularCohomologyMap Q (subspaceInclusion X U)
      (A := (subspaceInclusion X U) ⁻¹' A) (B := A) (fun _ hy => hy) n x = 0) :
    ∃ y : relativeSingularCohomology Q X B n,
      relativeSingularCohomologyMap Q (𝟙 X) (A := A) (B := B) (fun _ hy => hAB hy) n y = x := by
  let iB := subspaceInclusion X B
  let iU := subspaceInclusion X U
  let W := iB ⁻¹' U
  let A₀ := iB ⁻¹' A
  let j := subspaceInclusion (TopCat.of B) W
  let k := subspaceMap iB (A := W) (B := U) (fun _ hy => hy)
  have hC : W ∪ A₀ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    exact hcover z.property
  have hI := relativeCoverRestriction_injective (TopCat.of B) W A₀
    (hU.preimage iB.hom.continuous) (hA.preimage iB.hom.continuous) hC n
  apply relativeClass_lift Q X hAB
  apply hI
  rw [map_zero]
  have hcomp :
      relativeSingularCohomologyMap Q iB (A := A₀) (B := A) (fun _ hy => hy) n ≫
        relativeSingularCohomologyMap Q j (A := j ⁻¹' A₀) (B := A₀) (fun _ hy => hy) n =
      relativeSingularCohomologyMap Q iU (A := iU ⁻¹' A) (B := A) (fun _ hy => hy) n ≫
        relativeSingularCohomologyMap Q k (A := j ⁻¹' A₀) (B := iU ⁻¹' A) (fun _ hy => hy) n := by
    rw [relativeSingularCohomologyMap_comp, relativeSingularCohomologyMap_comp]
    rfl
  have he := ConcreteCategory.congr_hom hcomp x
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx, map_zero] at he

/-- Two disjoint neighbourhoods may be removed from the support of
a relative class, while retaining the original class after enlarging support. -/
theorem relativeClass_lift_of_disjoint_opens (X : TopCat.{0}) {A B U V : Set X}
    (hAB : A ⊆ B) (hA : IsOpen A) (hB : IsOpen B) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hcover : B ⊆ (U ∪ V) ∪ A) (n : ℕ) (x : relativeSingularCohomology Q X A n)
    (hxU : relativeSingularCohomologyMap Q (subspaceInclusion X U)
      (A := (subspaceInclusion X U) ⁻¹' A) (B := A) (fun _ hy => hy) n x = 0)
    (hxV : relativeSingularCohomologyMap Q (subspaceInclusion X V)
      (A := (subspaceInclusion X V) ⁻¹' A) (B := A) (fun _ hy => hy) n x = 0) :
    ∃ y : relativeSingularCohomology Q X B n,
      relativeSingularCohomologyMap Q (𝟙 X) (A := A) (B := B) (fun _ hy => hAB hy) n y = x := by
  let A₁ := A ∪ (B ∩ U)
  have hA₁ : IsOpen A₁ := hA.union (hB.inter hU)
  have h₀ : A ⊆ A₁ := Set.subset_union_left
  have h₁ : A₁ ⊆ B := Set.union_subset hAB Set.inter_subset_left
  have hU₀ : A₁ ⊆ U ∪ A := fun z hz => hz.elim Or.inr (fun hz' => Or.inl hz'.2)
  have hV₁ : B ⊆ V ∪ A₁ := by
    intro z hz
    rcases hcover hz with (hzU | hzV) | hzA
    · exact Or.inr (Or.inr ⟨hz,hzU⟩)
    · exact Or.inl hzV
    · exact Or.inr (Or.inl hzA)
  obtain ⟨x₁,hx₁⟩ := relativeClass_lift_of_open X h₀ hA hU hU₀ n x hxU
  let v := subspaceInclusion X V
  let S := v ⁻¹' A
  let T := v ⁻¹' A₁
  have hST : S ⊆ T := fun z hz => h₀ hz
  have hTS : T ⊆ S := by
    intro z hz
    rcases hz with hz | hz
    · exact hz
    · exact (Set.disjoint_left.mp hUV hz.2 z.property).elim
  let e := relativeSingularCohomologyMap Q (𝟙 (TopCat.of V)) (A := S) (B := T) (fun _ hz => hST hz) n
  let g := relativeSingularCohomologyMap Q (𝟙 (TopCat.of V)) (A := T) (B := S) (fun _ hz => hTS hz) n
  let v₀ := relativeSingularCohomologyMap Q v (A := S) (B := A) (fun _ hz => hz) n
  let v₁ := relativeSingularCohomologyMap Q v (A := T) (B := A₁) (fun _ hz => hz) n
  let F := relativeSingularCohomologyMap Q (𝟙 X) (A := A) (B := A₁) (fun _ hz => h₀ hz) n
  have hg : e ≫ g = 𝟙 _ := by
    dsimp only [e, g]
    rw [relativeSingularCohomologyMap_comp]
    change relativeSingularCohomologyMap Q (𝟙 (TopCat.of V)) (A := T) (B := T)
      (fun _ hz => hz) n = _
    exact relativeSingularCohomologyMap_id Q _ _ n
  have hv : v₁ ≫ e = F ≫ v₀ := by
    dsimp only [v₁, e, F, v₀]
    rw [relativeSingularCohomologyMap_comp, relativeSingularCohomologyMap_comp]
    rfl
  have hvx : e (v₁ x₁) = 0 := by
    change F x₁ = x at hx₁
    change v₀ x = 0 at hxV
    have he := ConcreteCategory.congr_hom hv x₁
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx₁, hxV] at he
  have hvx₁ : v₁ x₁ = 0 := by
    have he := ConcreteCategory.congr_hom hg (v₁ x₁)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply, hvx, map_zero] at he
    exact he.symm
  obtain ⟨y,hy⟩ := relativeClass_lift_of_open X h₁ hA₁ hV hV₁ n x₁ hvx₁
  refine ⟨y,?_⟩
  let G := relativeSingularCohomologyMap Q (𝟙 X) (A := A₁) (B := B) (fun _ hz => h₁ hz) n
  have he : G ≫ F = relativeSingularCohomologyMap Q (𝟙 X) (A := A) (B := B) (fun _ hz => hAB hz) n := by
    dsimp only [G, F]
    rw [relativeSingularCohomologyMap_comp]
    rfl
  rw [← he, ConcreteCategory.comp_apply, show G y = x₁ from hy]
  exact hx₁

#print axioms relativeClass_lift_of_open
#print axioms relativeClass_lift_of_disjoint_opens

end
end MumfordUpstream.RelativeTripleLift
