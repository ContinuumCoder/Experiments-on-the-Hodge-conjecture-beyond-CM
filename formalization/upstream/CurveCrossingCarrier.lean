import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-! A rectangular chart around one isolated lifted edge supplies a
carrying open and a closed transverse cut integral to that open.
The cut is contained in the local chart even when it reaches the sides
of the carrying strip. -/

namespace MumfordUpstream

open Set TopologicalSpace Topology

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private abbrev Box (R : ℝ) := Icc (-R) R ×ˢ Icc (-R) R
private abbrev Strip (R ε : ℝ) := Ioo (-R) R ×ˢ Ioo (-ε) ε

/-- Shrink finitely many crossing charts about distinct centers to
closed squares with pairwise disjoint images. Each square can be
required to lie within a previously selected radius and miss a chosen
closed set not containing its center. -/
theorem exists_disjoint_crossing_squares
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ι : Type} [Finite ι]
    (P : ι → OpenPartialHomeomorph (ℝ × ℝ) Y)
    (h₀ : ∀ i, 0 ∈ (P i).source)
    (hCenters : Function.Injective (fun i => P i 0))
    (upper : ι → ℝ) (hUpper : ∀ i, 0 < upper i)
    (F : ι → Set Y) (hF : ∀ i, IsClosed (F i)) (hFmiss : ∀ i, P i 0 ∉ F i) :
    ∃ R : ι → ℝ, (∀ i, 0 < R i ∧ R i ≤ upper i ∧ Box (R i) ⊆ (P i).source ∧
        Disjoint (P i '' Box (R i)) (F i)) ∧
      Pairwise (fun i j => Disjoint (P i '' Box (R i)) (P j '' Box (R j))) := by
  let f : ι → Y := fun i => P i 0
  obtain ⟨N,hN,hD⟩ := (Set.finite_range f).t2_separation
  let J (i : ι) := N (f i) ∩ (F i)ᶜ
  have hR : ∀ i : ι, ∃ r : ℝ, 0 < r ∧ r ≤ upper i ∧
      Box r ⊆ (P i).source ∩ (P i) ⁻¹' J i := by
    intro i
    have hO := (P i).isOpen_inter_preimage ((hN (f i)).2.inter (hF i).isOpen_compl)
    have hMem : (0 : ℝ × ℝ) ∈ (P i).source ∩ (P i) ⁻¹' J i :=
      ⟨h₀ i,(hN (f i)).1,hFmiss i⟩
    obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hMem)
    let q := min (r/2) (upper i)
    have hq : 0 < q := lt_min (half_pos hr) (hUpper i)
    have hqr : q < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    refine ⟨q,hq,min_le_right _ _,fun z hz => hSub (Metric.mem_ball.mpr ?_)⟩
    rw [Prod.dist_eq]
    apply max_lt
    · change dist z.1 0 < r
      rw [Real.dist_eq,sub_zero]
      exact (abs_le.mpr hz.1).trans_lt hqr
    · change dist z.2 0 < r
      rw [Real.dist_eq,sub_zero]
      exact (abs_le.mpr hz.2).trans_lt hqr
  choose R hR using hR
  have hI (k : ι) : P k '' Box (R k) ⊆ J k := by
    rintro y ⟨z,hz,rfl⟩
    exact ((hR k).2.2 hz).2
  refine ⟨R,fun i => ⟨(hR i).1,(hR i).2.1,(hR i).2.2.trans Set.inter_subset_left,?_⟩,?_⟩
  · exact Set.disjoint_left.mpr (fun y hyF hy => (hI i hyF).2 hy)
  · intro i j hij
    exact (hD ⟨i,rfl⟩ ⟨j,rfl⟩ (fun hh => hij (hCenters hh))).mono
      ((hI i).trans Set.inter_subset_left) ((hI j).trans Set.inter_subset_left)

/-- A prescribed thin section in the square supports a closed transverse
cut in the carrying open. The proof keeps the pointwise coordinates
on the smaller crossing strip. -/
theorem exists_crossing_cut_of_section
    {Y : Type} [TopologicalSpace Y] [T2Space Y] (U : Opens Y)
    (P : OpenPartialHomeomorph (ℝ × ℝ) Y) (R ε ω : ℝ)
    (hε : ε < R) (hω : ω < R)
    (hBox : Box R ⊆ P.source)
    (hSection : ∀ z ∈ Box R, P z ∈ U ↔ z.2 ∈ Ioo (-ε) ε) :
    ∃ (W : Opens U) (C : Set U), IsClosed C ∧ C ⊆ W ∧
      ∃ e : ↥(Strip R ε) ≃ₜ W,
        (∀ z : Strip R ε, (e z).val.val = P z.val) ∧
        ∀ z : Strip R ε, (e z).val ∈ C ↔ z.val.1 ∈ Icc (-ω) ω := by
  let B := Box R
  let L := Strip R ε
  let T := Icc (-ω) ω ×ˢ Icc (-R) R
  have hLB : L ⊆ B := by
    rintro z ⟨hz,ht⟩
    exact ⟨⟨hz.1.le,hz.2.le⟩,⟨(neg_le_neg hε.le).trans ht.1.le,ht.2.le.trans hε.le⟩⟩
  have hLS : L ⊆ P.source := hLB.trans hBox
  have hLo : IsOpen L := isOpen_Ioo.prod isOpen_Ioo
  have hW : IsOpen ((Subtype.val : U → Y) ⁻¹' (P '' L)) :=
    (P.isOpen_image_of_subset_source hLo hLS).preimage continuous_subtype_val
  let W : Opens U := ⟨(Subtype.val : U → Y) ⁻¹' (P '' L),hW⟩
  let C : Set U := (Subtype.val : U → Y) ⁻¹' (P '' T)
  have hTB : T ⊆ B := by
    rintro z ⟨hz,ht⟩
    exact ⟨⟨(neg_le_neg hω.le).trans hz.1,hz.2.trans hω.le⟩,ht⟩
  have hC : IsClosed C :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (P.continuousOn.mono (hTB.trans hBox))).isClosed.preimage continuous_subtype_val
  have hCW : C ⊆ W := by
    intro y hy
    obtain ⟨z,hz,he⟩ := hy
    have hU' : P z ∈ U := he.symm ▸ y.property
    have hz₂ := (hSection z (hTB hz)).mp hU'
    refine ⟨z,⟨⟨(neg_lt_neg hω).trans_le hz.1.1,hz.1.2.trans_lt hω⟩,hz₂⟩,he⟩
  let f (z : L) : W := ⟨⟨P z.val, (hSection _ (hLB z.property)).mpr z.property.2⟩,⟨z.val,z.property,rfl⟩⟩
  let g (y : W) : L := ⟨P.symm y.val.val,by
    obtain ⟨z,hz,he⟩ := y.property
    change P z = y.val.val at he
    rw [← he, P.left_inv (hLS hz)]
    exact hz⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp (P.continuousOn.mono hLS)
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact P.continuousOn_invFun.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun y => by
        obtain ⟨z,hz,he⟩ := y.property
        change P z = y.val.val at he
        exact he ▸ P.map_source (hLS hz))
  let e : L ≃ₜ W :=
    { toFun := f
      invFun := g
      left_inv := fun z => Subtype.ext (P.left_inv (hLS z.property))
      right_inv := fun y => Subtype.ext (Subtype.ext (P.right_inv (by
        obtain ⟨z,hz,he⟩ := y.property
        change P z = y.val.val at he
        exact he ▸ P.map_source (hLS hz))))
      continuous_toFun := hf
      continuous_invFun := hg }
  refine ⟨W,C,hC,hCW,e,fun _ => rfl,?_⟩
  intro z
  change P z.val ∈ P '' T ↔ z.val.1 ∈ Icc (-ω) ω
  constructor
  · rintro ⟨y,hy,he⟩
    exact P.injOn (hBox (hTB hy)) (hLS z.property) he ▸ hy.1
  · intro hz
    exact ⟨z.val,⟨hz,(hLB z.property).2⟩,rfl⟩

/-- The carrying open can be chosen to have a prescribed strip in
each crossing square, simultaneously, and to lie inside a given open. -/
theorem exists_crossing_carrier_family
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ι : Type} [Finite ι]
    (P : ι → OpenPartialHomeomorph (ℝ × ℝ) Y) (R ε : ι → ℝ)
    (hε₀ : ∀ i, 0 < ε i) (_hε : ∀ i, ε i < R i)
    (hBox : ∀ i, Box (R i) ⊆ (P i).source)
    (hDisjoint : Pairwise (fun i j => Disjoint (P i '' Box (R i)) (P j '' Box (R j))))
    (S : Set Y) (hS : ∀ i, ∀ z ∈ Box (R i), P i z ∈ S → z.2 = 0)
    (G : Opens Y) (hG : S ⊆ G)
    (hGStrip : ∀ i, ∀ z ∈ Box (R i), z.2 ∈ Ioo (-ε i) (ε i) → P i z ∈ G) :
    ∃ U : Opens Y, S ⊆ U ∧ U ≤ G ∧
      ∀ i, ∀ z ∈ Box (R i), P i z ∈ U ↔ z.2 ∈ Ioo (-ε i) (ε i) := by
  let H (i : ι) := (P i).source ∩ (Prod.snd ⁻¹' Ioo (-ε i) (ε i))
  have hH (i : ι) : IsOpen (H i) :=
    (P i).open_source.inter (isOpen_Ioo.preimage continuous_snd)
  let D (i : ι) := P i '' Box (R i)
  have hD (i : ι) : IsClosed (D i) := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    ((P i).continuousOn.mono (hBox i))).isClosed
  let V (i : ι) : Set Y := (P i '' H i) ∪ (D i)ᶜ
  have hV (i : ι) : IsOpen (V i) :=
    ((P i).isOpen_image_of_subset_source (hH i) Set.inter_subset_left).union (hD i).isOpen_compl
  let U : Opens Y := ⟨(G : Set Y) ∩ ⋂ i, V i, G.isOpen.inter (isOpen_iInter_of_finite hV)⟩
  have hU : S ⊆ U := by
    intro y hy
    refine ⟨hG hy,Set.mem_iInter.mpr ?_⟩
    intro i
    by_cases h : y ∈ D i
    · obtain ⟨z,hz,rfl⟩ := h
      refine Or.inl ⟨z,⟨hBox i hz,?_⟩,rfl⟩
      change z.2 ∈ Ioo (-ε i) (ε i)
      rw [hS i z hz hy]
      exact ⟨neg_lt_zero.mpr (hε₀ i),hε₀ i⟩
    · exact Or.inr h
  refine ⟨U,hU,Set.inter_subset_left,fun i z hz => ?_⟩
  constructor
  · intro h
    rcases Set.mem_iInter.mp h.2 i with h | h
    · obtain ⟨t,ht,he⟩ := h
      exact (P i).injOn ht.1 (hBox i hz) he ▸ ht.2
    · exact False.elim (h ⟨z,hz,rfl⟩)
  · intro h
    refine ⟨hGStrip i z hz h,Set.mem_iInter.mpr ?_⟩
    intro j
    classical
    by_cases he : i = j
    · subst j
      exact Or.inl ⟨z,⟨hBox i hz,h⟩,rfl⟩
    · exact Or.inr (fun hh => Set.disjoint_left.mp (hDisjoint he) ⟨z,hz,rfl⟩ hh)

/-- Two path supports that meet only in the crossing squares admit one
carrying open in which their intersections lie in the open vertical
segments. The entire part of the second support away from the crossings
is removed at once. -/
theorem exists_crossing_carrier_avoiding_path_support
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ι : Type} [Finite ι]
    (P : ι → OpenPartialHomeomorph (ℝ × ℝ) Y) (R ε : ι → ℝ)
    (hε₀ : ∀ i, 0 < ε i) (hε : ∀ i, ε i < R i)
    (hBox : ∀ i, Box (R i) ⊆ (P i).source)
    (hDisjoint : Pairwise (fun i j => Disjoint (P i '' Box (R i)) (P j '' Box (R j))))
    (S F : Set Y) (hF : IsClosed F)
    (hS : ∀ i, ∀ z ∈ Box (R i), P i z ∈ S → z.2 = 0)
    (hVertical : ∀ i, ∀ z ∈ Box (R i), P i z ∈ F → z.1 = 0)
    (hMeet : S ∩ F ⊆ ⋃ i, P i '' (Ioo (-R i) (R i) ×ˢ Ioo (-R i) (R i))) :
    ∃ U : Opens Y, S ⊆ U ∧
      (∀ i, ∀ z ∈ Box (R i), P i z ∈ U ↔ z.2 ∈ Ioo (-ε i) (ε i)) ∧
      (U : Set Y) ∩ F ⊆ ⋃ i, P i '' (({0} : Set ℝ) ×ˢ Ioo (-ε i) (ε i)) := by
  let Q := ⋃ i, P i '' (Ioo (-R i) (R i) ×ˢ Ioo (-R i) (R i))
  have hSubset (i : ι) :
      Ioo (-R i) (R i) ×ˢ Ioo (-R i) (R i) ⊆ Box (R i) := by
    rintro z ⟨hx,hy⟩
    exact ⟨⟨hx.1.le,hx.2.le⟩,⟨hy.1.le,hy.2.le⟩⟩
  have hQ : IsOpen Q := isOpen_iUnion (fun i =>
    (P i).isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) ((hSubset i).trans (hBox i)))
  let G : Opens Y := ⟨(F ∩ Qᶜ)ᶜ,(hF.inter hQ.isClosed_compl).isOpen_compl⟩
  have hG : S ⊆ G := fun y hy hn => hn.2 (hMeet ⟨hy,hn.1⟩)
  have hGS (i : ι) (z : ℝ × ℝ) (hz : z ∈ Box (R i)) (h : z.2 ∈ Ioo (-ε i) (ε i)) :
      P i z ∈ G := by
    rintro ⟨hzF,hn⟩
    have hx : z.1 = 0 := hVertical i z hz hzF
    have hR := (hε₀ i).trans (hε i)
    apply hn
    exact Set.mem_iUnion.mpr ⟨i,z,⟨by rw [hx]; exact ⟨neg_lt_zero.mpr hR,hR⟩,
      ⟨(neg_lt_neg (hε i)).trans h.1,h.2.trans (hε i)⟩⟩,rfl⟩
  obtain ⟨U,hU,hUG,hSect⟩ :=
    exists_crossing_carrier_family P R ε hε₀ hε hBox hDisjoint S hS G hG hGS
  refine ⟨U,hU,hSect,?_⟩
  rintro y ⟨hyU,hyF⟩
  have hyQ : y ∈ Q := by by_contra h; exact (hUG hyU) ⟨hyF,h⟩
  obtain ⟨i,z,hz,rfl⟩ := Set.mem_iUnion.mp hyQ
  have hz' := hSubset i hz
  exact Set.mem_iUnion.mpr ⟨i,z,⟨hVertical i z hz' hyF,(hSect i z hz').mp hyU⟩,rfl⟩

/-- In a square chart in which the edge is horizontal, its carrying open
can be chosen to be a thin strip on that square. The vertical closed cut
inside the strip is contained in the smaller chart. -/
theorem exists_crossing_carrier_cut
    {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (P : OpenPartialHomeomorph (ℝ × ℝ) Y) (R ε ω : ℝ)
    (hε : ε < R) (hω : ω < R)
    (hBox : Box R ⊆ P.source) (S : Set Y)
    (hS : ∀ z ∈ Box R, P z ∈ S → z.2 = 0) (hε₀ : 0 < ε) :
    ∃ (U : Opens Y) (W : Opens U) (C : Set U),
      S ⊆ U ∧ IsClosed C ∧ C ⊆ W ∧
      (∀ z ∈ Box R, P z ∈ U ↔ z.2 ∈ Ioo (-ε) ε) ∧
      ∃ e : ↥(Strip R ε) ≃ₜ W,
        (∀ z : Strip R ε, (e z).val.val = P z.val) ∧
        ∀ z : Strip R ε, (e z).val ∈ C ↔ z.val.1 ∈ Icc (-ω) ω := by
  let G : Opens Y := ⟨Set.univ,isOpen_univ⟩
  have hPair : Pairwise (fun i j : Unit => Disjoint (P '' Box R) (P '' Box R)) := by
    intro i j h
    exact False.elim (h (Subsingleton.elim i j))
  obtain ⟨U,hU,_,hSect⟩ := exists_crossing_carrier_family (fun _ : Unit => P)
    (fun _ => R) (fun _ => ε) (fun _ => hε₀) (fun _ => hε) (fun _ => hBox)
    hPair S (fun _ => hS) G (Set.subset_univ S) (fun _ _ _ _ => Set.mem_univ _)
  obtain ⟨W,C,hC,hCW,e,he,hCut⟩ :=
    exists_crossing_cut_of_section U P R ε ω hε hω hBox (hSect ())
  exact ⟨U,W,C,hU,hC,hCW,hSect (),e,he,hCut⟩

#print axioms exists_crossing_cut_of_section
#print axioms exists_disjoint_crossing_squares
#print axioms exists_crossing_carrier_family
#print axioms exists_crossing_carrier_avoiding_path_support
#print axioms exists_crossing_carrier_cut

end

end MumfordUpstream
