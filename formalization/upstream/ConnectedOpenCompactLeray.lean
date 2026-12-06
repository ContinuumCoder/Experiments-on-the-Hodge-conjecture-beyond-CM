import MumfordUpstream.LerayFiberRestriction
import MumfordUpstream.ConnectedOpenCompactSupport

/-! The compact Leray edge can be checked on neighborhoods of the
fibres. Compact support on a principal open treats all omitted values at once. -/

namespace MumfordUpstream.ConnectedOpenBetti

open CategoryTheory TopologicalSpace Set
open Mumford.CurveDerivedPushforward Mumford.DeligneIntersectionComplex
open Mumford.CurveConstantExtension Mumford.LerayFiberRestriction
open MumfordUpstream.CompactPunctureGerms MumfordUpstream.CompactInteriorOrthogonality
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open scoped Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev B (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _

/-- The compact edge vanishes if the original Betti class is locally zero
on the base, including at the omitted parameters. -/
theorem bettiCompactLerayEdge_zero_of_all_germs {X S : TopCat.{0}} (f : X ⟶ S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) (s : S)
    (x : B X n) (h : ∀ t : S, bettiNeighborhoodGerm f n t x = 0) :
    bettiCompactLerayEdge f I n s x = 0 := by
  obtain ⟨u, hu⟩ := (firstStepToBetti_range_iff_all_germs_zero f I n s x).mpr h
  rw [← hu]
  unfold bettiCompactLerayEdge firstStepToBetti
  simp only [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  have hx : lerayStepOne f (n : ℤ) u ∈ (lerayStepOne f (n : ℤ)).hom.range := ⟨u, rfl⟩
  exact LinearMap.mem_ker.mp ((lerayStepOne_range_eq_ker_edge f (n : ℤ)) ▸ hx)

/-- Compactly supported lifts in the inverse image of a base open have
zero Betti germs at the omitted parameters. -/
theorem bettiNeighborhoodGerm_zero_of_interiorExtension
    (d : ℕ) {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M]
    {S : TopCat.{0}} [T2Space S] (f : TopCat.of M ⟶ S) (V : Opens S)
    (n : ℕ) (x : B (TopCat.of M) n)
    (h : x ∈ (interiorExtension ((Opens.map f).obj V) n).hom.range)
    (s : S) (hs : s ∉ V) : bettiNeighborhoodGerm f n s x = 0 := by
  let X := TopCat.of M
  let U := (Opens.map f).obj V
  obtain ⟨N, hN, hzero⟩ := (mem_interiorExtension_range_iff_exists_neighborhood_zero U n x).mp h
  let W : Opens S :=
    ⟨(f '' (N : Set X)ᶜ)ᶜ, (N.isOpen.isClosed_compl.isCompact.image f.hom.continuous).isClosed.isOpen_compl⟩
  have hsW : s ∈ W := by
    rintro ⟨y, hy, rfl⟩
    exact hy (hN hs)
  let T := (Opens.map f).obj W
  have hT : T ≤ N := by
    intro y hy
    by_contra hn
    exact hy ⟨y, hn, rfl⟩
  let j := (Opens.toTopCat X).map (homOfLE hT)
  have hj : j ≫ (Opens.inclusion' (X := X) N) = T.inclusion' := by
    ext y
    rfl
  refine (bettiNeighborhoodGerm_eq_zero_iff f n s x).mpr ⟨W, hsW, ?_⟩
  change Functor.singularCohomologyPullback Q T.inclusion' n x = 0
  rw [← hj, Functor.singularCohomologyPullback_comp, ConcreteCategory.comp_apply]
  change Functor.singularCohomologyPullback Q j n
    (subspaceCohomologyRestriction Q X (N : Set X) n x) = 0
  rw [hzero, map_zero]

/-- A compact family with a connected open-intersection basis has zero
edge in the degree complementary to one if that degree vanishes in the
neighborhoods of the retained fibres. -/
theorem bettiCompactLerayEdge_zero_of_connectedBasis
    (d : ℕ) {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M]
    [LocallyPathConnectedSpace M] [StronglyLocallyContractibleSpace M] [MetrizableSpace M]
    {S : TopCat.{0}} [T2Space S] (f : TopCat.of M ⟶ S) (V : Opens S)
    (I : InjectiveResolution (constantRationalSheaf (TopCat.of M))) (n : ℕ) (hn : n + 1 = 2 * d)
    (hconn : HasConnectedPreimageBasis ((Opens.map f).obj V).inclusion')
    (x : B (TopCat.of M) n) (s : S)
    (hOpen : ∀ t ∈ V, bettiNeighborhoodGerm f n t x = 0) :
    bettiCompactLerayEdge f I n s x = 0 := by
  apply bettiCompactLerayEdge_zero_of_all_germs f I n s x
  intro t
  by_cases ht : t ∈ V
  · exact hOpen t ht
  · exact bettiNeighborhoodGerm_zero_of_interiorExtension d f V n x
      (interiorExtension_surjective_of_connectedBasis d I ((Opens.map f).obj V) n hn hconn x) t ht

#print axioms bettiCompactLerayEdge_zero_of_connectedBasis

end

end MumfordUpstream.ConnectedOpenBetti
