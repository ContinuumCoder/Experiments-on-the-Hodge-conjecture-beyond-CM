import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas

/-! A compact set admits a common time interval for compatible local motions. -/

namespace Mumford.Cubic

open Set Filter
open scoped Topology

noncomputable section

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A continuous map on each member of an open cover is continuous
on their union. This version uses restrictions to the open subtypes. -/
theorem continuousOn_uncurry_of_open_local (W : Set M) (J : Set ℝ)
    (Φ : W → ℝ → N) (hJ : IsOpen J)
    (h : ∀ x : W, ∃ (V : Set W) (_ : IsOpen V) (_ : x ∈ V),
      ContinuousOn (fun p : V × ℝ => Φ p.1.val p.2) (univ ×ˢ J)) :
    ContinuousOn (fun p : W × ℝ => Φ p.1 p.2) (univ ×ˢ J) := by
  intro p hp
  obtain ⟨V,hV,hVp,hΦ⟩ := h p.1
  let T := V ×ˢ J
  have hT : IsOpen T := hV.prod hJ
  have hpt : p ∈ T := ⟨hVp,hp.2⟩
  have hIncl : Continuous (fun q : T => ((⟨q.val.1,q.property.1⟩ : V),q.val.2)) :=
    (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val))
  have h' : ContinuousOn (fun q : W × ℝ => Φ q.1 q.2) T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hh : ContinuousOn (fun q : T => Φ q.val.1 q.val.2) univ :=
      hΦ.comp hIncl.continuousOn (fun q _ => ⟨mem_univ _,q.property.2⟩)
    exact continuousOn_univ.mp hh
  exact ((h' p hpt).continuousAt (hT.mem_nhds hpt)).continuousWithinAt

/-- A positive local time scale over each member of an open cover
of a compact set can be replaced by one positive time scale. -/
theorem compact_cover_common_time (K : Set M) (hK : IsCompact K)
    (U : M → Set M) (hU : ∀ x, IsOpen (U x)) (hCover : ∀ x ∈ K, x ∈ U x)
    (ε : M → ℝ) (hε : ∀ x, 0 < ε x) :
    ∃ S : Finset M, K ⊆ ⋃ x ∈ S, U x ∧
      ∃ a : ℝ, 0 < a ∧ ∀ x ∈ S, a ≤ ε x := by
  classical
  have hSubset : K ⊆ ⋃ x, U x := fun x hx => mem_iUnion.mpr ⟨x,hCover x hx⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U hU hSubset
  refine ⟨S,hS,?_⟩
  clear hS
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨a,ha,ha'⟩ := ih
    refine ⟨min a (ε x),lt_min ha (hε x),fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ha' y hy)

/-- Local motions with the same initial point can be glued over a compact
set when their trajectories agree on the common time interval. -/
theorem compact_glue_local_motions (K : Set M) (hK : IsCompact K)
    (U : M → Set M) (hU : ∀ x, IsOpen (U x)) (hCover : ∀ x ∈ K, x ∈ U x)
    (ε : M → ℝ) (hε : ∀ x, 0 < ε x) (F : (x : M) → U x → ℝ → N)
    (hF : ∀ x, ContinuousOn (fun p : U x × ℝ => F x p.1 p.2) (univ ×ˢ Ioo (-ε x) (ε x)))
    (hEq : ∀ (i j : M) (x : U i) (y : U j), x.val = y.val →
      EqOn (F i x) (F j y) (Ioo (-min (ε i) (ε j)) (min (ε i) (ε j)))) :
    ∃ (W : Set M) (_ : IsOpen W) (_ : K ⊆ W) (a : ℝ) (_ : 0 < a) (Φ : W → ℝ → N),
      ContinuousOn (fun p : W × ℝ => Φ p.1 p.2) (univ ×ˢ Ioo (-a) a) ∧
      ∀ x : W, ∃ (i : M) (hi : x.val ∈ U i), a ≤ ε i ∧ EqOn (Φ x) (F i ⟨x.val,hi⟩) (Ioo (-a) a) := by
  classical
  obtain ⟨A,hA,a,ha,ha'⟩ := compact_cover_common_time K hK U hU hCover ε hε
  let W := ⋃ i ∈ A, U i
  have hW : IsOpen W := isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i
  have hRep (x : W) : ∃ i, i ∈ A ∧ x.val ∈ U i := by
    simpa only [W,mem_iUnion,exists_prop] using x.property
  choose j hjA hj using hRep
  let Φ (x : W) := F (j x) ⟨x.val,hj x⟩
  refine ⟨W,hW,hA,a,ha,Φ,?_,fun x => ⟨j x,hj x,ha' _ (hjA x),fun _ _ => rfl⟩⟩
  apply continuousOn_uncurry_of_open_local _ _ _ isOpen_Ioo
  intro x
  let i := j x
  let V : Set W := Subtype.val ⁻¹' U i
  have hV : IsOpen V := (hU i).preimage continuous_subtype_val
  refine ⟨V,hV,hj x,?_⟩
  let ι (y : V) : U i := ⟨y.val.val,y.property⟩
  have hι : Continuous ι := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hi : a ≤ ε i := ha' _ (hjA x)
  have hcomp := (hF i).comp ((hι.comp continuous_fst).prodMk continuous_snd).continuousOn
    (s := (univ : Set V) ×ˢ Ioo (-a) a)
    (fun p hp => ⟨mem_univ _,(Ioo_subset_Ioo (neg_le_neg hi) hi) hp.2⟩)
  apply hcomp.congr
  intro p hp
  have htime : a ≤ min (ε (j p.1.val)) (ε i) := le_min (ha' _ (hjA p.1.val)) hi
  exact hEq _ _ ⟨p.1.val.val,hj p.1.val⟩ (ι p.1) rfl
    ((Ioo_subset_Ioo (neg_le_neg htime) htime) hp.2)

#print axioms continuousOn_uncurry_of_open_local
#print axioms compact_cover_common_time
#print axioms compact_glue_local_motions

end
end Mumford.Cubic
