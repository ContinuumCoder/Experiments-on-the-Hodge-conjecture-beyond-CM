import MumfordUpstream.PolarBoxLocalOrientation
import OAI.AlgebraicGeometry.CycleClass.Thom.BinarySmallCupReversal

/-! The ordered transverse cup of the actual coordinate wall classes. -/

namespace MumfordUpstream.TransverseSquareOrientation

open CategoryTheory
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Thom.BinarySmallCupReversal.Constructions.TwoSupportCommutativity
  (twoSupportCup_graded_comm)
open OAI.AlgebraicGeometry.CycleClass.Thom.BinarySmallSwap.Constructions (unionSwap)
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.SupportCup.Constructions
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.LocalHomology

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

private abbrev Q := ModuleCat.of ℚ ℚ

theorem relativeRationalCochainsMap_comp {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) {A : Set X} {B : Set Y} {C : Set Z}
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) :
    relativeSingularCochainsMap Q g hg ≫ relativeSingularCochainsMap Q f hf =
      relativeSingularCochainsMap Q (f ≫ g) (hg.comp hf) := by
  apply (cancel_mono (relativeCochainInclusion Q X A)).mp
  rw [Category.assoc, relativeCochainInclusion_naturality,
    ← Category.assoc, relativeCochainInclusion_naturality,
    relativeCochainInclusion_naturality, Category.assoc, Functor.singularPullback_comp]

/-- Reversing the two degree-one walls changes the sign of the native
point evaluation, with the punctured pair kept fixed. -/
theorem reversedWallCup_standardLocalClass_evaluation
    (c : WallCocycle 0) (d : WallCocycle 1)
    (hc : HasAffineWallJumps 0 c) (hd : HasAffineWallJumps 1 d) :
    let P := ({0}ᶜ : Set E)
    ∀ h : Set.MapsTo (𝟙 E) P (wallComplement 1 ∪ wallComplement 0),
    RelativeUniversalCoefficient.relativeRationalHomologyEvaluation E P 2
      (relativeSingularCohomologyMap Q (𝟙 E) h 2
        (twoSupportCohomologyCup E (wallComplement 1) (wallComplement 0)
          (wallComplement_isOpen 1) (wallComplement_isOpen 0) 1 1
          (Representatives.cochainClass _ 1 d) (Representatives.cochainClass _ 1 c)))
      (FundamentalClass.Singular.standardLocalClass ℤ 2) = -1 := by
  intro P h
  let A := wallComplement 0
  let B := wallComplement 1
  let a := Representatives.cochainClass _ 1 c
  let b := Representatives.cochainClass _ 1 d
  let hAB : Set.MapsTo (𝟙 E) P (A ∪ B) := fun x hx => by
    change x ∈ wallComplement 0 ∪ wallComplement 1
    rw [wallComplement_union]
    exact hx
  let hSwap : Set.MapsTo (𝟙 E) (A ∪ B) (B ∪ A) := fun _ hx => hx.elim Or.inr Or.inl
  let cupA := twoSupportCohomologyCup E A B (wallComplement_isOpen 0) (wallComplement_isOpen 1) 1 1 a b
  let cupB := twoSupportCohomologyCup E B A (wallComplement_isOpen 1) (wallComplement_isOpen 0) 1 1 b a
  have hCom : cupA = -relativeSingularCohomologyMap Q (𝟙 E) hSwap 2 cupB := by
    have h' := twoSupportCup_graded_comm E A B
      (wallComplement_isOpen 0) (wallComplement_isOpen 1) 1 1 a b
    simpa only [Nat.mul_one,pow_one,eqToHom_refl,CategoryTheory.ConcreteCategory.id_apply,
      neg_one_smul,unionSwap] using h'
  have hC :
      relativeSingularCohomologyMap Q (𝟙 E) hAB 2
        (relativeSingularCohomologyMap Q (𝟙 E) hSwap 2 cupB) =
      relativeSingularCohomologyMap Q (𝟙 E) h 2 cupB := by
    have hcMap : relativeSingularCochainsMap Q (𝟙 E) hSwap ≫
        relativeSingularCochainsMap Q (𝟙 E) hAB = relativeSingularCochainsMap Q (𝟙 E) h := by
      simpa only [Category.id_comp] using relativeRationalCochainsMap_comp (𝟙 E) (𝟙 E) hAB hSwap
    have he := congrArg (fun k => HomologicalComplex.homologyMap k 2) hcMap
    rw [HomologicalComplex.homologyMap_comp] at he
    exact ConcreteCategory.congr_hom he cupB
  have hEval := wallCup_standardLocalClass_evaluation c d hc hd
  change RelativeUniversalCoefficient.relativeRationalHomologyEvaluation E P 2
    (relativeSingularCohomologyMap Q (𝟙 E) hAB 2 cupA)
      (FundamentalClass.Singular.standardLocalClass ℤ 2) = 1 at hEval
  rw [hCom,map_neg,hC,map_neg,LinearMap.neg_apply] at hEval
  exact neg_eq_iff_eq_neg.mp hEval

/-- Ordered coordinate wall classes retain their normalization after
pullback from the plane to a relative pair. Their evaluation uses the
image of its actual integral orientation class. -/
theorem reversedWallCup_pullback_evaluation
    (X : TopCat.{0}) (g : X ⟶ E) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (fA : Set.MapsTo g A (wallComplement 1)) (fB : Set.MapsTo g B (wallComplement 0))
    (c : WallCocycle 0) (d : WallCocycle 1)
    (hc : HasAffineWallJumps 0 c) (hd : HasAffineWallJumps 1 d) :
    ∀ (fP : Set.MapsTo g (A ∪ B) ({0}ᶜ : Set E))
      (z : relativeSingularHomology X (A ∪ B) 2) (n : ℤ), n ≠ 0 →
      FundamentalClass.Singular.standardLocalClass ℤ 2 =
        n • relativeSingularHomologyMap g fP 2 z →
    RelativeUniversalCoefficient.relativeRationalHomologyEvaluation X (A ∪ B) 2
      (twoSupportCohomologyCup X A B hA hB 1 1
        (relativeSingularCohomologyMap Q g fA 1 (Representatives.cochainClass _ 1 d))
        (relativeSingularCohomologyMap Q g fB 1 (Representatives.cochainClass _ 1 c))) z =
      -(n : ℚ)⁻¹ := by
  intro fP z n hn hOrient
  let P₀ := ({0}ᶜ : Set E)
  let A₀ := wallComplement 1
  let B₀ := wallComplement 0
  let h₀ : Set.MapsTo (𝟙 E) P₀ (A₀ ∪ B₀) := fun w hw => by
    change w ∈ wallComplement 1 ∪ wallComplement 0
    rw [Set.union_comm,wallComplement_union]
    exact hw
  let hAB := fA.union_union fB
  let γ := twoSupportCohomologyCup E A₀ B₀ (wallComplement_isOpen 1) (wallComplement_isOpen 0)
    1 1 (Representatives.cochainClass _ 1 d) (Representatives.cochainClass _ 1 c)
  rw [twoSupportCohomologyCup_naturality X A B hA hB 1 1
    g A₀ B₀ (wallComplement_isOpen 1) (wallComplement_isOpen 0) fA fB]
  have hC :
      relativeSingularCohomologyMap Q g hAB 2 γ =
      relativeSingularCohomologyMap Q g fP 2
        (relativeSingularCohomologyMap Q (𝟙 E) h₀ 2 γ) := by
    have hcMap : relativeSingularCochainsMap Q (𝟙 E) h₀ ≫
        relativeSingularCochainsMap Q g fP = relativeSingularCochainsMap Q g hAB := by
      simpa only [Category.comp_id] using relativeRationalCochainsMap_comp g (𝟙 E) fP h₀
    have he := congrArg (fun k => HomologicalComplex.homologyMap k 2) hcMap
    rw [HomologicalComplex.homologyMap_comp] at he
    exact (ConcreteCategory.congr_hom he γ).symm
  change RelativeUniversalCoefficient.relativeRationalHomologyEvaluation X (A ∪ B) 2
    (relativeSingularCohomologyMap Q g hAB 2 γ) z = _
  rw [hC,RelativeUniversalCoefficient.relativeRationalHomologyEvaluation_naturality]
  have he := reversedWallCup_standardLocalClass_evaluation c d hc hd h₀
  change RelativeUniversalCoefficient.relativeRationalHomologyEvaluation E P₀ 2
    (relativeSingularCohomologyMap Q (𝟙 E) h₀ 2 γ)
      (FundamentalClass.Singular.standardLocalClass ℤ 2) = -1 at he
  rw [hOrient,map_zsmul,zsmul_eq_mul] at he
  have hRat : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rw [← one_div,← neg_div]
  apply (eq_div_iff hRat).mpr
  exact (mul_comm _ _).trans he

#print axioms reversedWallCup_standardLocalClass_evaluation
#print axioms reversedWallCup_pullback_evaluation

end

end MumfordUpstream.TransverseSquareOrientation
