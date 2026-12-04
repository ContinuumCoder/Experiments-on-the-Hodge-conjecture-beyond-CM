import MumfordUpstream.BranchStarReplacement
import MumfordUpstream.RelativeIntervalSubdivision
import MumfordUpstream.CyclicPeriodSupportedIntersection

/-! The rational difference of two adjacent lifts can be regularized
at a common endpoint by one genuine circle arc. -/

namespace MumfordUpstream

open CategoryTheory Set
open Mumford.CyclicPeriodField
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private abbrev Chains (X : TopCat.{0}) := Evaluation.singularScalarChains (R := ℚ) X

theorem periodEdge_split {X : TopCat.{0}} (p : TopCat.I ⟶ X) (a : unitInterval) :
    ∃ z : (Chains X).X 2, (Chains X).d 2 1 z =
      periodEdge (R := ℚ) (affineTimePath 0 a ≫ p) +
      periodEdge (R := ℚ) (affineTimePath a 1 ≫ p) - periodEdge (R := ℚ) p := by
  let cuts (j : ℕ) : unitInterval := if j = 0 then 0 else if j = 1 then a else 1
  have hm : Monotone cuts := by
    intro j k h
    unfold cuts
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | omega
  obtain ⟨z,hz⟩ := singularPathEdge_finite_subdivide (R := ℚ) p cuts 1
    (by simp [cuts]) (by simp [cuts]) hm
  refine ⟨z, ?_⟩
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,cuts,show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide,one_ne_zero,↓reduceIte,singularPathEdge,periodEdge] using hz

/-- Opposite real slopes meeting at a branch value give disjoint
tails after the initial radial pieces of the second interval are
removed. The statement applies through the actual parameter map. -/
theorem disjoint_opposite_real_interval_tail
    {X : TopCat.{0}} {B : Type} (q : X → B) (f : ℂ → B) (hf : Function.Injective f)
    (a c : TopCat.I ⟶ X) (p : ℂ) (σ τ : ℝ) (hσ : 0 < σ) (hτ : τ < 0)
    (ha : ∀ t : TopCat.I, q (a t) = f (p+(t.down.val : ℂ)*σ))
    (hc : ∀ t : TopCat.I, q (c t) = f (p+(t.down.val : ℂ)*τ))
    (t : unitInterval) (ht : 0 < t.val) :
    Disjoint (range a) (range (affineTimePath t 1 ≫ c)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  have hP : q (c (affineTimePath t 1 y)) = q (a x) := congrArg q hy
  rw [ha,hc] at hP
  have h : (affineTimePath t 1 y).down.val * τ = x.down.val * σ := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_mul]
    exact add_left_cancel (hf hP)
  have hTime : 0 < (affineTimePath t 1 y).down.val :=
    ht.trans_le (affineTimePath_between t 1 le_top y).1
  exact (mul_neg_of_pos_of_neg hTime hτ).not_ge (h.symm ▸ mul_nonneg x.down.property.1 hσ.le)

private theorem branchPairArc_boundary {D : TopCat.{0}} [ContractibleSpace D]
    (r s g : TopCat.I ⟶ D) (h₀ : s 0 = r 0)
    (hg₀ : g 0 = r 1) (hg₁ : g 1 = s 1) :
    ∃ z : (Chains D).X 2, (Chains D).d 2 1 z =
      periodEdge (R := ℚ) s - periodEdge (R := ℚ) r - periodEdge (R := ℚ) g := by
  let w := periodEdge (R := ℚ) s - periodEdge (R := ℚ) r - periodEdge (R := ℚ) g
  have hW : (Chains D).d 1 0 w = 0 := by
    dsimp only [w]
    rw [map_sub,map_sub,periodEdge_boundary,periodEdge_boundary,periodEdge_boundary,h₀,hg₀,hg₁]
    abel
  let z : ChainRepresentatives.chainCycles (Chains D) 1 :=
    ⟨w,(ChainRepresentatives.mem_chainCycles_iff_succ (Chains D) 0 _).mpr hW⟩
  have h0 : Limits.IsZero ((Chains D).homology 1) :=
    CubicalTriangulationComparison.isZero_continuousSingularHomology_of_contractible
      (ModuleCat.of ℚ ℚ) D 1 (by decide)
  let : Subsingleton ((Chains D).homology 1) := ModuleCat.subsingleton_of_isZero h0
  exact (ChainRepresentatives.chainClass_eq_zero_iff_exists (Chains D) 1 z).mp (Subsingleton.elim _ _)

/-- Replace the two initial radial subpaths by an actual arc joining
their tips. The resulting closed chain represents the same class on
the compact curve. -/
theorem periodPathsDifference_replace_initial_arc
    {X D : TopCat.{0}} [ContractibleSpace D] (u : D ⟶ X)
    (a c : TopCat.I ⟶ X) (h₀ : c 0 = a 0) (h₁ : c 1 = a 1)
    (a₀ c₀ : unitInterval) (r s g : TopCat.I ⟶ D)
    (hr : affineTimePath 0 a₀ ≫ a = r ≫ u) (hs : affineTimePath 0 c₀ ≫ c = s ≫ u)
    (hrs : s 0 = r 0) (hg₀ : g 0 = r 1) (hg₁ : g 1 = s 1) :
    ∃ z : ChainRepresentatives.chainCycles (Chains X) 1,
      z.val = periodEdge (R := ℚ) (affineTimePath c₀ 1 ≫ c) -
        periodEdge (R := ℚ) (affineTimePath a₀ 1 ≫ a) + periodEdge (R := ℚ) (g ≫ u) ∧
      ChainRepresentatives.chainClass _ 1 z =
        ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁) := by
  obtain ⟨za,ha⟩ := periodEdge_split a a₀
  obtain ⟨zc,hc⟩ := periodEdge_split c c₀
  obtain ⟨z,hz⟩ := branchPairArc_boundary r s g hrs hg₀ hg₁
  let U := singularScalarChainMap (R := ℚ) u
  have hU := ConcreteCategory.congr_hom (U.comm 2 1) z
  simp only [ConcreteCategory.comp_apply] at hU
  rw [hz,map_sub,map_sub] at hU
  have hp (q : TopCat.I ⟶ D) : U.f 1 (periodEdge (R := ℚ) q) =
      periodEdge (R := ℚ) (q ≫ u) := periodEdge_pushforward q u
  simp_rw [hp] at hU
  rw [← hr,← hs] at hU
  let y := zc - za - U.f 2 z
  let w := periodPathsDifference (R := ℚ) a c h₀ h₁
  let W := periodEdge (R := ℚ) (affineTimePath c₀ 1 ≫ c) -
        periodEdge (R := ℚ) (affineTimePath a₀ 1 ≫ a) + periodEdge (R := ℚ) (g ≫ u)
  have hy : (Chains X).d 2 1 y = W - w.val := by
    dsimp only [y,W]
    rw [map_sub,map_sub,ha,hc,hU]
    change _ = _ - (periodEdge (R := ℚ) c-periodEdge (R := ℚ) a)
    abel
  have hW : (Chains X).d 1 0 W = 0 := by
    have hh := (ChainRepresentatives.mem_chainCycles_iff_succ (Chains X) 0 _).mp w.property
    have hD := ConcreteCategory.congr_hom ((Chains X).d_comp_d 2 1 0) y
    simp only [ConcreteCategory.comp_apply,ModuleCat.hom_zero,LinearMap.zero_apply] at hD
    rw [hy,map_sub,hh,sub_zero] at hD
    exact hD
  let z' : ChainRepresentatives.chainCycles (Chains X) 1 :=
    ⟨W,(ChainRepresentatives.mem_chainCycles_iff_succ (Chains X) 0 _).mpr hW⟩
  exact ⟨z',rfl,(ChainRepresentatives.chainClass_eq_iff_exists (Chains X) 1 z' w).mpr ⟨y,hy⟩⟩

/-- Pairing a supported cocycle with the original closed difference is
the relative evaluation on its replacement arc if the remaining
tails are outside the support. -/
theorem relativeEvaluation_periodPathsDifference_initial_arc
    {X D : TopCat.{0}} [ContractibleSpace D] (u : D ⟶ X)
    (a c : TopCat.I ⟶ X) (h₀ : c 0 = a 0) (h₁ : c 1 = a 1)
    (a₀ c₀ : unitInterval) (r s g : TopCat.I ⟶ D)
    (hr : affineTimePath 0 a₀ ≫ a = r ≫ u) (hs : affineTimePath 0 c₀ ≫ c = s ≫ u)
    (hrs : s 0 = r 0) (hg₀ : g 0 = r 1) (hg₁ : g 1 = s 1)
    (w : TopCat.I ⟶ X) (hw : g ≫ u = w)
    (A : Set X) (α : relativeSingularCohomology (ModuleCat.of ℚ ℚ) X A 1)
    (hTailC : ∀ t : TopCat.I, (affineTimePath c₀ 1 ≫ c) t ∈ A)
    (hTailA : ∀ t : TopCat.I, (affineTimePath a₀ 1 ≫ a) t ∈ A)
    (hW₀ : w 0 ∈ A) (hW₁ : w 1 ∈ A) :
    Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) X 1
      (relativeCohomologyInclusion (ModuleCat.of ℚ ℚ) X A 1 α)
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁)) =
    relativeHomologyEvaluation (ModuleCat.of ℚ ℚ) X A 1 α
      (ChainRepresentatives.chainClass _ 1 (relativePathCycle w hW₀ hW₁)) := by
  subst w
  obtain ⟨z,hz,hZ⟩ := periodPathsDifference_replace_initial_arc u a c h₀ h₁ a₀ c₀ r s g hr hs hrs hg₀ hg₁
  rw [← hZ]
  exact relativeHomologyEvaluation_arc_of_two_tails A α (affineTimePath c₀ 1 ≫ c)
    (affineTimePath a₀ 1 ≫ a) (g ≫ u) hTailC hTailA hW₀ hW₁ z hz

#print axioms periodPathsDifference_replace_initial_arc
#print axioms relativeEvaluation_periodPathsDifference_initial_arc
#print axioms disjoint_opposite_real_interval_tail

end

end MumfordUpstream
