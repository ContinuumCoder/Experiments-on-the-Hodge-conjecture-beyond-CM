import OAI.AlgebraicTopology.Duality.Poincare.OpenRational
import OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-! Extending a Betti class that vanishes near the omitted stratum. -/

namespace MumfordUpstream.ResolutionOpenCohomologyLift

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicTopology.Duality.Poincare.OpenRational
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev Betti {X : TopCat.{0}} (U : Opens X) (n : ℕ) :=
  Basic.singularCohomology (ModuleCat.of ℚ ℚ) (TopCat.of U) n

private abbrev restrict {X : TopCat.{0}} {U V : Opens X} (h : U ≤ V) (n : ℕ) :=
  Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ)
    (TopCat.ofHom (ContinuousMap.inclusion h)) n

private theorem extendFunctional {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℚ A] [Module ℚ B] (f : A →ₗ[ℚ] B) (a : Module.Dual ℚ A)
    (h : f.ker ≤ a.ker) : ∃ b : Module.Dual ℚ B, b.comp f = a := by
  let e := f.quotKerEquivRange
  let b₀ : Module.Dual ℚ f.range := (f.ker.liftQ a h).comp e.symm.toLinearMap
  refine ⟨Subspace.dualLift f.range b₀, ?_⟩
  ext x
  change Subspace.dualLift f.range b₀ (f x) = a x
  have hx : f x ∈ f.range := LinearMap.mem_range_self f x
  rw [Subspace.dualLift_of_mem hx]
  change (f.ker.liftQ a h) (e.symm ⟨f x,hx⟩) = a x
  have he : e (Submodule.Quotient.mk x) = (⟨f x,hx⟩ : f.range) :=
    Subtype.ext (f.quotKerEquivRange_apply_mk x)
  rw [← he, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]

/-- On the union of two opens, a rational Betti class on the first open
that restricts to zero on the overlap extends with zero restriction to
the second open. -/
theorem betti_extends_from_zero_overlap {X : TopCat.{0}} (U V : Opens X) (n : ℕ)
    (a : Betti U n) (ha : restrict (show U ⊓ V ≤ U from inf_le_left) n a = 0) :
    ∃ b : Betti (U ⊔ V) n,
      restrict (show U ≤ U ⊔ V from le_sup_left) n b = a ∧
      restrict (show V ≤ U ⊔ V from le_sup_right) n b = 0 := by
  let f := openRationalMayerVietorisFirst U V n
  let g := openRationalMayerVietorisSecond U V n
  let S := ShortComplex.mk f g (openRationalMayerVietorisFirst_second U V n)
  let e (W : Opens X) := UniversalCoefficient.singularUniversalCoefficientEquiv
    (F := ℚ) (TopCat.of W) n
  let first : S.X₂ ⟶ openRationalHomology U n := biprod.fst
  let a₀ : Module.Dual ℚ S.X₂ := (e U a).comp first.hom
  have hfg : f.hom.range = g.hom.ker :=
    (S.moduleCat_exact_iff_range_eq_ker).mp (openRationalMayerVietoris_exact_middle U V n)
  have hfa : a₀.comp f.hom = 0 := by
    have hι : f ≫ first = openRationalHomologyMap (show U ⊓ V ≤ U from inf_le_left) n :=
      biprod.lift_fst _ _
    have he := singularUniversalCoefficientEquiv_naturality
      (TopCat.ofHom (ContinuousMap.inclusion (show U ⊓ V ≤ U from inf_le_left))) n a
    change e (U ⊓ V) (restrict _ n a) = _ at he
    rw [ha,map_zero] at he
    change (e U a).comp (f ≫ first).hom = 0
    rw [hι]
    exact he.symm
  have hker : g.hom.ker ≤ a₀.ker := by
    rw [← hfg]
    rintro _ ⟨x,rfl⟩
    exact LinearMap.congr_fun hfa x
  obtain ⟨b₀,hb₀⟩ := extendFunctional g.hom a₀ hker
  let b := (e (U ⊔ V)).symm b₀
  have hb : e (U ⊔ V) b = b₀ := (e (U ⊔ V)).apply_symm_apply _
  refine ⟨b, (e U).injective ?_, (e V).injective ?_⟩
  · have hu : e U (restrict (show U ≤ U ⊔ V from le_sup_left) n b) =
        (e (U ⊔ V) b).comp (openRationalHomologyMap (show U ≤ U ⊔ V from le_sup_left) n).hom :=
      singularUniversalCoefficientEquiv_naturality _ _ _
    rw [hu,hb]
    have hι : (biprod.inl : openRationalHomology U n ⟶ S.X₂) ≫ g =
      openRationalHomologyMap (show U ≤ U ⊔ V from le_sup_left) n := biprod.inl_desc _ _
    rw [← hι,ModuleCat.hom_comp,← LinearMap.comp_assoc,hb₀]
    change (e U a).comp ((biprod.inl : openRationalHomology U n ⟶ S.X₂) ≫ first).hom = _
    rw [biprod.inl_fst,ModuleCat.hom_id,LinearMap.comp_id]
  · have hv : e V (restrict (show V ≤ U ⊔ V from le_sup_right) n b) =
        (e (U ⊔ V) b).comp (openRationalHomologyMap (show V ≤ U ⊔ V from le_sup_right) n).hom :=
      singularUniversalCoefficientEquiv_naturality _ _ _
    rw [hv,hb,map_zero]
    have hι : (biprod.inr : openRationalHomology V n ⟶ S.X₂) ≫ g =
      openRationalHomologyMap (show V ≤ U ⊔ V from le_sup_right) n := biprod.inr_desc _ _
    rw [← hι,ModuleCat.hom_comp,← LinearMap.comp_assoc,hb₀]
    change (e U a).comp ((biprod.inr : openRationalHomology V n ⟶ S.X₂) ≫ first).hom = 0
    rw [biprod.inr_fst,ModuleCat.hom_zero,LinearMap.comp_zero]

private theorem restrict_restrict {X : TopCat.{0}} {U V W : Opens X}
    (h : U ≤ V) (g : V ≤ W) (n : ℕ) (x : Betti W n) :
    restrict h n (restrict g n x) = restrict (h.trans g) n x := by
  have he : (TopCat.ofHom (ContinuousMap.inclusion h) : TopCat.of U ⟶ TopCat.of V) ≫
      TopCat.ofHom (ContinuousMap.inclusion g) =
      TopCat.ofHom (ContinuousMap.inclusion (h.trans g)) := by
    apply TopCat.ext
    intro z
    rfl
  dsimp only [restrict]
  rw [← ConcreteCategory.comp_apply, ← Functor.singularCohomologyPullback_comp, he]

/-- A class that vanishes towards two disjoint omitted strata extends
across both, with zero restriction to the two chosen neighbourhoods. -/
theorem betti_extends_across_two_neighborhoods {X : TopCat.{0}} (U V₀ V₁ : Opens X) (n : ℕ)
    (hdisj : Disjoint V₀ V₁) (a : Betti U n)
    (h₀ : restrict (show U ⊓ V₀ ≤ U from inf_le_left) n a = 0)
    (h₁ : restrict (show U ⊓ V₁ ≤ U from inf_le_left) n a = 0) :
    ∃ b : Betti ((U ⊔ V₀) ⊔ V₁) n,
      restrict (show U ≤ (U ⊔ V₀) ⊔ V₁ from le_sup_left.trans le_sup_left) n b = a ∧
      restrict (show V₀ ≤ (U ⊔ V₀) ⊔ V₁ from le_sup_right.trans le_sup_left) n b = 0 ∧
      restrict (show V₁ ≤ (U ⊔ V₀) ⊔ V₁ from le_sup_right) n b = 0 := by
  obtain ⟨c,hc,hc₀⟩ := betti_extends_from_zero_overlap U V₀ n a h₀
  have he : (U ⊔ V₀) ⊓ V₁ = U ⊓ V₁ := by
    rw [inf_sup_right, disjoint_iff.mp hdisj, sup_bot_eq]
  have hsub : (U ⊔ V₀) ⊓ V₁ ≤ U ⊓ V₁ := he.le
  have hc₁ : restrict (show (U ⊔ V₀) ⊓ V₁ ≤ U ⊔ V₀ from inf_le_left) n c = 0 := by
    rw [← restrict_restrict (hsub.trans inf_le_left)
      (show U ≤ U ⊔ V₀ from le_sup_left), hc,
      ← restrict_restrict hsub (show U ⊓ V₁ ≤ U from inf_le_left), h₁, map_zero]
  obtain ⟨b,hb,hb₁⟩ := betti_extends_from_zero_overlap (U ⊔ V₀) V₁ n c hc₁
  refine ⟨b, ?_, ?_, hb₁⟩
  · rw [← restrict_restrict (show U ≤ U ⊔ V₀ from le_sup_left)
      (show U ⊔ V₀ ≤ (U ⊔ V₀) ⊔ V₁ from le_sup_left), hb, hc]
  · rw [← restrict_restrict (show V₀ ≤ U ⊔ V₀ from le_sup_right)
      (show U ⊔ V₀ ≤ (U ⊔ V₀) ⊔ V₁ from le_sup_left), hb, hc₀]

#print axioms betti_extends_from_zero_overlap
#print axioms betti_extends_across_two_neighborhoods

end
end MumfordUpstream.ResolutionOpenCohomologyLift
