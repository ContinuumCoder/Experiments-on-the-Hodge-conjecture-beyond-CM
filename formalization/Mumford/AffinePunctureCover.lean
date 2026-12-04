import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A two-open cover of the punctured affine line

In real coordinates, cut upward from each puncture. The complement of
the cuts contracts below all punctures. Disjoint thin vertical strips
cover the cuts, and their intersection with the first open splits into
left and right pieces. Each strip and each piece is convex.
-/

namespace Mumford.AffinePunctureCover

open Set TopologicalSpace

noncomputable section

variable {ι : Type*}

/-- Coordinates and disjoint widths for finitely many punctures. -/
structure Punctures (ι : Type*) where
  x : ι → ℝ
  y : ι → ℝ
  width : ι → ℝ
  width_pos : ∀ i, 0 < width i
  disjointWindows : Pairwise (fun i j => Disjoint
    (Ioo (x i - width i) (x i + width i)) (Ioo (x j - width j) (x j + width j)))
  below : ℝ
  below_lt : ∀ i, below < y i

variable (P : Punctures ι)

/-- The actual affine plane with the finite puncture set removed. -/
def puncturedPlane : Set (ℝ × ℝ) := (Set.range fun i => (P.x i, P.y i))ᶜ

theorem puncturedPlane_isOpen [Finite ι] : IsOpen (puncturedPlane P) :=
  (Set.finite_range fun i => (P.x i, P.y i)).isClosed.isOpen_compl

/-- The open complement of the upward closed rays. -/
def slitPlane : Set (ℝ × ℝ) := {p | ∀ i, p.1 ≠ P.x i ∨ p.2 < P.y i}

private def window (i : ι) : Set ℝ := Ioo (P.x i - P.width i) (P.x i + P.width i)

/-- The open strip around one upward slit, starting strictly above its puncture. -/
def strip (i : ι) : Set (ℝ × ℝ) := window P i ×ˢ Ioi (P.y i)

/-- The union of the disjoint strips, the second open of the cover. -/
def strips : Set (ℝ × ℝ) := ⋃ i, strip P i

/-- The left component of a strip cut by its own slit. -/
def leftStrip (i : ι) : Set (ℝ × ℝ) := Ioo (P.x i - P.width i) (P.x i) ×ˢ Ioi (P.y i)

/-- The right component of a strip cut by its own slit. -/
def rightStrip (i : ι) : Set (ℝ × ℝ) := Ioo (P.x i) (P.x i + P.width i) ×ˢ Ioi (P.y i)

private theorem coordinate_mem_window (i : ι) : P.x i ∈ window P i := by
  exact ⟨by linarith [P.width_pos i], by linarith [P.width_pos i]⟩

private theorem other_coordinate_not_mem_window {i j : ι} (hij : i ≠ j) : P.x j ∉ window P i := by
  intro hz
  exact (Set.disjoint_left.mp (P.disjointWindows hij)) hz (coordinate_mem_window P j)

theorem slitPlane_isOpen [Finite ι] : IsOpen (slitPlane P) := by
  classical
  have hed : slitPlane P = ⋂ i : ι, ({p : ℝ × ℝ | p.1 ≠ P.x i} ∪ {p : ℝ × ℝ | p.2 < P.y i}) := by
    ext p
    simp [slitPlane]
  rw [hed]
  exact isOpen_iInter_of_finite fun i =>
    (isClosed_eq continuous_fst continuous_const).isOpen_compl.union (isOpen_lt continuous_snd continuous_const)

theorem strip_isOpen (i : ι) : IsOpen (strip P i) := isOpen_Ioo.prod isOpen_Ioi

theorem strips_isOpen : IsOpen (strips P) := isOpen_iUnion (strip_isOpen P)

theorem slitPlane_subset_puncturedPlane : slitPlane P ⊆ puncturedPlane P := by
  rintro p hp ⟨i, rfl⟩
  rcases hp i with hn | hn
  · exact hn rfl
  · exact (lt_irrefl _ hn)

theorem strip_subset_puncturedPlane (i : ι) : strip P i ⊆ puncturedPlane P := by
  classical
  rintro p hp ⟨j, rfl⟩
  by_cases h : i = j
  · subst j
    exact lt_irrefl (P.y i) (show P.y i < P.y i from hp.2)
  · exact other_coordinate_not_mem_window P h hp.1

theorem slitPlane_union_strips : slitPlane P ∪ strips P = puncturedPlane P := by
  refine Set.Subset.antisymm (Set.union_subset (slitPlane_subset_puncturedPlane P)
    (Set.iUnion_subset (strip_subset_puncturedPlane P))) ?_
  intro p hp
  by_cases hs : p ∈ slitPlane P
  · exact Or.inl hs
  · have hh : ∃ i, p.1 = P.x i ∧ P.y i ≤ p.2 := by
      simpa only [slitPlane, Set.mem_ofPred_eq, not_forall, not_or, not_not, not_lt] using hs
    obtain ⟨i, hi, hy⟩ := hh
    have hy' : P.y i < p.2 := lt_of_le_of_ne hy (fun e => hp ⟨i, Prod.ext hi.symm e⟩)
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨by rw [hi]; exact coordinate_mem_window P i, hy'⟩⟩)

theorem slitPlane_inter_strips : slitPlane P ∩ strips P = ⋃ i, leftStrip P i ∪ rightStrip P i := by
  classical
  ext p
  constructor
  · rintro ⟨hU, hV⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hV
    have hn : p.1 ≠ P.x i := (hU i).resolve_right (not_lt.mpr (le_of_lt hi.2))
    rcases lt_or_gt_of_ne hn with h | h
    · exact Set.mem_iUnion.mpr ⟨i, Or.inl ⟨⟨hi.1.1, h⟩, hi.2⟩⟩
    · exact Set.mem_iUnion.mpr ⟨i, Or.inr ⟨⟨h, hi.1.2⟩, hi.2⟩⟩
  · intro hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    have hW : p.1 ∈ window P i := hi.elim
      (fun h => ⟨h.1.1, h.1.2.trans (coordinate_mem_window P i).2⟩)
      (fun h => ⟨(coordinate_mem_window P i).1.trans h.1.1, h.1.2⟩)
    have hn : p.1 ≠ P.x i := hi.elim (fun h => ne_of_lt h.1.2) (fun h => ne_of_gt h.1.1)
    refine ⟨?_, Set.mem_iUnion.mpr ⟨i, ⟨hW, hi.elim (fun h => h.2) (fun h => h.2)⟩⟩⟩
    intro j
    refine Or.inl ?_
    by_cases h : i = j
    · exact h ▸ hn
    · intro e
      exact other_coordinate_not_mem_window P h (e ▸ hW)

theorem strips_pairwise_disjoint : Pairwise (fun i j => Disjoint (strip P i) (strip P j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hp hq
  exact (Set.disjoint_left.mp (P.disjointWindows hij)) hp.1 hq.1

theorem strip_contractible (i : ι) : ContractibleSpace (strip P i) :=
  ((convex_Ioo _ _).prod (convex_Ioi _)).contractibleSpace
    ⟨(P.x i, P.y i + 1), coordinate_mem_window P i, by change P.y i < P.y i + 1; linarith⟩

theorem leftStrip_contractible (i : ι) : ContractibleSpace (leftStrip P i) :=
  ((convex_Ioo _ _).prod (convex_Ioi _)).contractibleSpace
    ⟨(P.x i - P.width i / 2, P.y i + 1),
      ⟨by linarith [P.width_pos i], by linarith [P.width_pos i]⟩,
      by change P.y i < P.y i + 1; linarith⟩

theorem rightStrip_contractible (i : ι) : ContractibleSpace (rightStrip P i) :=
  ((convex_Ioo _ _).prod (convex_Ioi _)).contractibleSpace
    ⟨(P.x i + P.width i / 2, P.y i + 1),
      ⟨by linarith [P.width_pos i], by linarith [P.width_pos i]⟩,
      by change P.y i < P.y i + 1; linarith⟩

private def midpoint : slitPlane P := ⟨(0, P.below), fun i => Or.inr (P.below_lt i)⟩

private def projectBelow : C(slitPlane P, slitPlane P) :=
  ⟨fun p => ⟨(p.val.1, P.below), fun i => Or.inr (P.below_lt i)⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _⟩

private def verticalMove : ContinuousMap.Homotopy (.id (slitPlane P)) (projectBelow P) where
  toContinuousMap :=
    ⟨fun p => ⟨(p.2.val.1, (1 - (p.1 : ℝ)) * p.2.val.2 + (p.1 : ℝ) * P.below), by
      intro i
      rcases p.2.property i with he | he
      · exact Or.inl he
      · refine Or.inr ?_
        have h0 := p.1.property.1
        have h1 := p.1.property.2
        by_cases ht : (p.1 : ℝ) = 0
        · simpa only [ht, sub_zero, one_mul, zero_mul, add_zero] using he
        · have ht' : 0 < (p.1 : ℝ) := lt_of_le_of_ne h0 (Ne.symm ht)
          nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr he.le),
            mul_pos ht' (sub_pos.mpr (P.below_lt i))]⟩, by fun_prop⟩
  map_zero_left p := by ext <;> simp
  map_one_left p := by ext <;> simp [projectBelow]

private def horizontalMove : ContinuousMap.Homotopy (projectBelow P) (.const (slitPlane P) (midpoint P)) where
  toContinuousMap :=
    ⟨fun p => ⟨((1 - (p.1 : ℝ)) * p.2.val.1, P.below), fun i => Or.inr (P.below_lt i)⟩, by fun_prop⟩
  map_zero_left p := by ext <;> simp [projectBelow]
  map_one_left p := by ext <;> simp [midpoint]

/-- The common slit-plane complement is contractible by vertical descent
below all punctures followed by horizontal contraction. -/
theorem slitPlane_contractible : ContractibleSpace (slitPlane P) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨midpoint P, ⟨(verticalMove P).trans (horizontalMove P)⟩⟩

private def toOpen (A : Set (ℝ × ℝ)) (hA : IsOpen A) : Opens (puncturedPlane P) :=
  ⟨Subtype.val ⁻¹' A, hA.preimage continuous_subtype_val⟩

private def toOpenHomeomorph {A : Set (ℝ × ℝ)} (hA : IsOpen A) (h : A ⊆ puncturedPlane P) :
    toOpen P A hA ≃ₜ A where
  toFun z := ⟨z.val.val, z.property⟩
  invFun z := ⟨⟨z.val, h z.property⟩, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem leftStrip_subset_strip (i : ι) : leftStrip P i ⊆ strip P i := by
  rintro p ⟨h, hy⟩
  exact ⟨⟨h.1, h.2.trans (coordinate_mem_window P i).2⟩, hy⟩

private theorem rightStrip_subset_strip (i : ι) : rightStrip P i ⊆ strip P i := by
  rintro p ⟨h, hy⟩
  exact ⟨⟨(coordinate_mem_window P i).1.trans h.1, h.2⟩, hy⟩

/-- The slit complement as an open of the punctured space itself. -/
def slitOpen [Finite ι] : Opens (puncturedPlane P) :=
  toOpen P (slitPlane P) (slitPlane_isOpen P)

/-- One strip as an open of the punctured space itself. -/
def stripOpen (i : ι) : Opens (puncturedPlane P) := toOpen P (strip P i) (strip_isOpen P i)

/-- The left and right overlap components as opens of the punctured space. -/
def overlapOpen : Sum ι ι → Opens (puncturedPlane P)
  | Sum.inl i => toOpen P (leftStrip P i) (isOpen_Ioo.prod isOpen_Ioi)
  | Sum.inr i => toOpen P (rightStrip P i) (isOpen_Ioo.prod isOpen_Ioi)

theorem slitOpen_sup_strips [Finite ι] : slitOpen P ⊔ iSup (stripOpen P) = ⊤ := by
  apply Opens.ext
  refine Set.ext fun z => ?_
  have hz : z.val ∈ slitPlane P ∪ strips P := (slitPlane_union_strips P).symm ▸ z.property
  change z ∈ slitOpen P ⊔ iSup (stripOpen P) ↔ z ∈ (⊤ : Opens (puncturedPlane P))
  simp only [Opens.mem_sup, Opens.mem_iSup, Opens.mem_top, iff_true]
  rcases hz with h | h
  · exact Or.inl h
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show z.val ∈ ⋃ i, strip P i from h)
    exact Or.inr ⟨i, hi⟩

theorem slitOpen_inf_strips [Finite ι] : slitOpen P ⊓ iSup (stripOpen P) = iSup (overlapOpen P) := by
  apply Opens.ext
  refine Set.ext fun z => ?_
  change z ∈ slitOpen P ⊓ iSup (stripOpen P) ↔ z ∈ iSup (overlapOpen P)
  simp only [Opens.mem_inf, Opens.mem_iSup]
  have he : z.val ∈ slitPlane P ∩ strips P ↔ z.val ∈ ⋃ i, leftStrip P i ∪ rightStrip P i := by
    rw [slitPlane_inter_strips]
  constructor
  · rintro ⟨hu, hv⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (he.mp ⟨hu, Set.mem_iUnion.mpr hv⟩)
    exact hi.elim (fun h => ⟨Sum.inl i, h⟩) (fun h => ⟨Sum.inr i, h⟩)
  · rintro ⟨i, hi⟩
    have h := he.mpr (Set.mem_iUnion.mpr (match i with
      | Sum.inl j => ⟨j, Or.inl hi⟩
      | Sum.inr j => ⟨j, Or.inr hi⟩))
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (show z.val ∈ ⋃ j, strip P j from h.2)
    exact ⟨h.1, ⟨j, hj⟩⟩

theorem stripOpen_pairwise_disjoint : Pairwise (fun i j => Disjoint (stripOpen P i) (stripOpen P j)) := by
  intro i j hij
  rw [disjoint_iff]
  ext z
  change (z.val ∈ strip P i ∧ z.val ∈ strip P j) ↔ False
  exact ⟨fun hz => (Set.disjoint_left.mp (strips_pairwise_disjoint P hij)) hz.1 hz.2, False.elim⟩

theorem overlapOpen_pairwise_disjoint : Pairwise (fun i j => Disjoint (overlapOpen P i) (overlapOpen P j)) := by
  intro a b hab
  rw [disjoint_iff]
  ext z
  change (z ∈ overlapOpen P a ∧ z ∈ overlapOpen P b) ↔ False
  refine ⟨fun ⟨ha, hb⟩ => ?_, False.elim⟩
  have h i j (hij : i ≠ j) (hi : z.val ∈ strip P i) (hj : z.val ∈ strip P j) :=
    (Set.disjoint_left.mp (strips_pairwise_disjoint P hij)) hi hj
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      exact h i j (fun e => hab (congrArg Sum.inl e)) (leftStrip_subset_strip P i ha) (leftStrip_subset_strip P j hb)
    | inr j =>
      by_cases he : i = j
      · subst j
        exact lt_asymm (show z.val.1 < P.x i from ha.1.2) (show P.x i < z.val.1 from hb.1.1)
      · exact h i j he (leftStrip_subset_strip P i ha) (rightStrip_subset_strip P j hb)
  | inr i =>
    cases b with
    | inl j =>
      by_cases he : i = j
      · subst j
        exact lt_asymm (show z.val.1 < P.x i from hb.1.2) (show P.x i < z.val.1 from ha.1.1)
      · exact h i j he (rightStrip_subset_strip P i ha) (leftStrip_subset_strip P j hb)
    | inr j =>
      exact h i j (fun e => hab (congrArg Sum.inr e)) (rightStrip_subset_strip P i ha) (rightStrip_subset_strip P j hb)

theorem slitOpen_contractible [Finite ι] : ContractibleSpace (slitOpen P) := by
  let : ContractibleSpace (slitPlane P) := slitPlane_contractible P
  exact (toOpenHomeomorph P _ (slitPlane_subset_puncturedPlane P)).contractibleSpace

theorem stripOpen_contractible (i : ι) : ContractibleSpace (stripOpen P i) := by
  let : ContractibleSpace (strip P i) := strip_contractible P i
  exact (toOpenHomeomorph P _ (strip_subset_puncturedPlane P i)).contractibleSpace

theorem overlapOpen_contractible (i : Sum ι ι) : ContractibleSpace (overlapOpen P i) := by
  cases i with
  | inl j =>
    let : ContractibleSpace (leftStrip P j) := leftStrip_contractible P j
    let e : overlapOpen P (.inl j) ≃ₜ leftStrip P j :=
      toOpenHomeomorph P (isOpen_Ioo.prod isOpen_Ioi)
        ((leftStrip_subset_strip P j).trans (strip_subset_puncturedPlane P j))
    exact e.contractibleSpace
  | inr j =>
    let : ContractibleSpace (rightStrip P j) := rightStrip_contractible P j
    let e : overlapOpen P (.inr j) ≃ₜ rightStrip P j :=
      toOpenHomeomorph P (isOpen_Ioo.prod isOpen_Ioi)
        ((rightStrip_subset_strip P j).trans (strip_subset_puncturedPlane P j))
    exact e.contractibleSpace

/-- The punctured plane remains path connected. Every strip meets the slit
complement in one of its contractible overlap components. -/
theorem puncturedPlane_pathConnected : PathConnectedSpace (puncturedPlane P) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  let : ContractibleSpace (slitPlane P) := slitPlane_contractible P
  have hSlit : IsPathConnected (slitPlane P) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  let o := midpoint P
  refine ⟨o.val, slitPlane_subset_puncturedPlane P o.property, fun p hp => ?_⟩
  have hu : p ∈ slitPlane P ∪ strips P := (slitPlane_union_strips P).symm ▸ hp
  rcases hu with h | h
  · exact (hSlit.joinedIn o.val o.property p h).mono (slitPlane_subset_puncturedPlane P)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show p ∈ ⋃ i, strip P i from h)
    let : ContractibleSpace (strip P i) := strip_contractible P i
    have hStrip : IsPathConnected (strip P i) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    let b : ℝ × ℝ := (P.x i - P.width i / 2, P.y i + 1)
    have hbL : b ∈ leftStrip P i := by
      change (P.x i - P.width i < P.x i - P.width i / 2 ∧ P.x i - P.width i / 2 < P.x i) ∧
        P.y i < P.y i + 1
      exact ⟨⟨by linarith [P.width_pos i], by linarith [P.width_pos i]⟩, by linarith⟩
    have hb : b ∈ slitPlane P ∩ strips P := by
      rw [slitPlane_inter_strips]
      exact Set.mem_iUnion.mpr ⟨i, Or.inl hbL⟩
    exact ((hSlit.joinedIn o.val o.property b hb.1).mono (slitPlane_subset_puncturedPlane P)).trans
      ((hStrip.joinedIn b (leftStrip_subset_strip P i hbL) p hi).mono (strip_subset_puncturedPlane P i))

#print axioms slitPlane_union_strips
#print axioms slitPlane_inter_strips
#print axioms slitPlane_contractible
#print axioms puncturedPlane_pathConnected

end

end Mumford.AffinePunctureCover
