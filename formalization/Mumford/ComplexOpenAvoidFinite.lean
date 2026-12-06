import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Subpath

/-! Paths in an open complex plane can be moved off a finite set. -/

namespace Mumford.ComplexOpenAvoidFinite

open Metric Set
open scoped unitInterval

private def inclusion {U V : Set ℂ} (h : V ⊆ U) : C(V,U) :=
  ⟨fun z => ⟨z.val, h z.property⟩, continuous_subtype_val.subtype_mk _⟩

private def restrictPath {X : Type*} [TopologicalSpace X] {S : Set X} {x y : S}
    (p : Path x.val y.val) (hp : ∀ t, p t ∈ S) : Path x y where
  toContinuousMap := ⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

theorem isPathConnected_ball_remove_finite (c : ℂ) {r : ℝ} (hr : 0 < r)
    {D : Set ℂ} (hD : D.Finite) : IsPathConnected (ball c r \ D) := by
  have hRank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  let e := OpenPartialHomeomorph.univBall c r
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source c r
  have ht : e.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  let E := e.symm '' (D ∩ ball c r)
  have hE : E.Finite := (hD.inter_of_left _).image _
  have hEq : e '' Eᶜ = ball c r \ D := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hw' : w ∈ e.source := hs ▸ mem_univ w
      have hball : e w ∈ ball c r := ht ▸ e.map_source hw'
      refine ⟨hball,fun h => hw ?_⟩
      exact ⟨e w,⟨h,hball⟩,e.left_inv hw'⟩
    · rintro ⟨hz,hzD⟩
      have hz' : z ∈ e.target := ht.symm ▸ hz
      refine ⟨e.symm z,?_,e.right_inv hz'⟩
      rintro ⟨w,hw,hEq⟩
      have hw' : w ∈ e.target := ht.symm ▸ hw.2
      have hwz : w = z := (e.right_inv hw').symm.trans ((congrArg e hEq).trans (e.right_inv hz'))
      exact hzD (hwz ▸ hw.1)
  rw [← hEq]
  exact (hE.countable.isPathConnected_compl_of_one_lt_rank hRank).image
    (OpenPartialHomeomorph.continuous_univBall c r)

private theorem homotopic_in_ball {U : Set ℂ} {x y : U} (p q : Path x y)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (h : ball c r ⊆ U)
    (hp : ∀ t, (p t).val ∈ ball c r) (hq : ∀ t, (q t).val ∈ ball c r) :
    p.Homotopic q := by
  let x' : ball c r := ⟨x.val, p.source ▸ hp 0⟩
  let y' : ball c r := ⟨y.val, p.target ▸ hp 1⟩
  let P : Path x' y' := restrictPath (p.map continuous_subtype_val) hp
  let Q : Path x' y' := restrictPath (q.map continuous_subtype_val) hq
  let : ContractibleSpace (ball c r : Set ℂ) := contractibleSpace_ball hr
  have hPQ := (SimplyConnectedSpace.paths_homotopic P Q).map (inclusion h)
  exact hPQ

private theorem exists_path_in_punctured_ball {U V : Set ℂ}
    (hUV : (U \ V).Finite) {c : ℂ} {r : ℝ} (hr : 0 < r) (hB : ball c r ⊆ U)
    (x y : V) (hx : x.val ∈ ball c r) (hy : y.val ∈ ball c r) :
    ∃ p : Path x y, ∀ t, (p t).val ∈ ball c r := by
  have h := isPathConnected_ball_remove_finite c hr hUV
  have hX : x.val ∈ ball c r \ (U \ V) := ⟨hx,fun h => h.2 x.property⟩
  have hY : y.val ∈ ball c r \ (U \ V) := ⟨hy,fun h => h.2 y.property⟩
  obtain ⟨p,hp⟩ := h.joinedIn x.val hX y.val hY
  have hv (t : I) : p t ∈ V := by
    by_contra hn
    exact (hp t).2 ⟨hB (hp t).1,hn⟩
  exact ⟨restrictPath p hv,fun t => (hp t).1⟩

private abbrev pathClass {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) :=
  Path.Homotopic.Quotient.mk p

private def initialSubpath {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) (t : I) :
    Path a (p t) := (p.subpath 0 t).cast p.source.symm rfl

private theorem initialSubpath_trans_subpath {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path a b) (s t : I) :
    (pathClass (initialSubpath p s)).trans (pathClass (p.subpath s t)) = pathClass (initialSubpath p t) := by
  have cast_trans {x x' y z : X} (h : x' = x)
      (A : Path.Homotopic.Quotient x y) (B : Path.Homotopic.Quotient y z) :
      (A.cast h rfl).trans B = (A.trans B).cast h rfl := by
    subst x'
    simp
  unfold initialSubpath pathClass
  rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast, cast_trans,
    Path.Homotopic.mk_subpath_trans_mk_subpath]

private theorem trans_in_set {U : Set ℂ} {a b c : U} (p : Path a b) (q : Path b c)
    {S : Set ℂ} (hp : ∀ t, (p t).val ∈ S) (hq : ∀ t, (q t).val ∈ S) :
    ∀ t, ((p.trans q) t).val ∈ S := by
  intro t
  have ht : (p.trans q) t ∈ range (p.trans q) := mem_range_self t
  rw [Path.trans_range] at ht
  rcases ht with ⟨v,hv⟩ | ⟨v,hv⟩
  · rw [← hv]
    exact hp v
  · rw [← hv]
    exact hq v

private def ReachableInBall {U V : Set ℂ} (h : V ⊆ U) {x y : V}
    (p : Path (inclusion h x) (inclusion h y)) (s : I) (c : ℂ) (r : ℝ) : Prop :=
  ∃ b : V, b.val ∈ ball c r ∧ ∃ q : Path (p s) (inclusion h b),
    (∀ t, (q t).val ∈ ball c r) ∧
    ∃ w : Path x b,
      (pathClass (initialSubpath p s)).trans (pathClass q) = pathClass (w.map (inclusion h).continuous)

private theorem transfer_path_in_ball {U V : Set ℂ} (h : V ⊆ U)
    (hFin : (U \ V).Finite) {x y : V}
    (p : Path (inclusion h x) (inclusion h y)) {s t : I} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hB : ball c r ⊆ U) (hSub : ∀ u, ((p.subpath s t) u).val ∈ ball c r)
    (hReach : ReachableInBall h p t c r) (b' : V) (hb' : b'.val ∈ ball c r)
    (q' : Path (p s) (inclusion h b')) (hq' : ∀ u, (q' u).val ∈ ball c r) :
    ∃ w : Path x b',
      (pathClass (initialSubpath p s)).trans (pathClass q') = pathClass (w.map (inclusion h).continuous) := by
  obtain ⟨b,hb,q,hq,w,hw⟩ := hReach
  obtain ⟨l,hl⟩ := exists_path_in_punctured_ball hFin hr hB b b' hb hb'
  let l' := l.map (inclusion h).continuous
  have hl' (u : I) : (l' u).val ∈ ball c r := hl u
  have hTail : ∀ u, (((p.subpath s t).trans (q.trans l')) u).val ∈ ball c r :=
    trans_in_set _ _ hSub (trans_in_set q l' hq hl')
  have hqEq : pathClass q' = pathClass ((p.subpath s t).trans (q.trans l')) :=
    Path.Homotopic.Quotient.eq.mpr (homotopic_in_ball q' _ hr hB hq' hTail)
  refine ⟨w.trans l,?_⟩
  have hPrefix := initialSubpath_trans_subpath p s t
  simp only [pathClass] at hqEq hw hPrefix ⊢
  rw [hqEq, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.trans_assoc, hPrefix,
    ← Path.Homotopic.Quotient.trans_assoc, hw, Path.map_trans, Path.Homotopic.Quotient.mk_trans]

private theorem advance_to_ball {U V : Set ℂ} (h : V ⊆ U)
    (hFin : (U \ V).Finite) {x y : V}
    (p : Path (inclusion h x) (inclusion h y)) {s t : I} {c c' : ℂ} {r r' : ℝ}
    (hr : 0 < r) (hB : ball c r ⊆ U) (hSub : ∀ u, ((p.subpath s t) u).val ∈ ball c r)
    (hReach : ReachableInBall h p t c r) (hs' : (p s).val ∈ ball c' r') :
    ReachableInBall h p s c' r' := by
  have hs : (p s).val ∈ ball c r := by simpa only [Path.source] using hSub 0
  obtain ⟨e,he,hE⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_ball) (p s).val ⟨hs,hs'⟩
  obtain ⟨w,hw⟩ := (isPathConnected_ball_remove_finite (p s).val he hFin).nonempty
  have hwB : w ∈ ball c r ∩ ball c' r' := hE hw.1
  let b' : V := ⟨w,by by_contra hn; exact hw.2 ⟨hB hwB.1,hn⟩⟩
  let bridge := Path.segment (p s).val w
  have hb (u : I) : bridge u ∈ ball c r ∩ ball c' r' := by
    have hm : bridge u ∈ range bridge := mem_range_self u
    rw [show range bridge = segment ℝ (p s).val w from Path.range_segment _ _] at hm
    exact ((convex_ball c r).inter (convex_ball c' r')).segment_subset ⟨hs,hs'⟩ hwB hm
  let q' : Path (p s) (inclusion h b') := restrictPath bridge (fun u => hB (hb u).1)
  exact ⟨b',hwB.2,q',fun u => (hb u).2,
    transfer_path_in_ball h hFin p hr hB hSub hReach b' hwB.1 q' (fun u => (hb u).1)⟩

private theorem append_cast_refl {X : Type*} [TopologicalSpace X] {a b b' : X}
    (p : Path a b) (h : b' = b) :
    (pathClass (p.cast rfl h)).trans (pathClass ((Path.refl b).cast h rfl)) = pathClass p := by
  subst b'
  rw [Path.cast_rfl_rfl, Path.cast_rfl_rfl]
  exact Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.trans_refl p)

/-- A path with endpoints outside the deleted set has a representative
with the same endpoints and image outside that set. -/
theorem exists_homotopic_path_avoiding_finite {U V : Set ℂ} (hU : IsOpen U)
    (h : V ⊆ U) (hFin : (U \ V).Finite) {x y : V}
    (p : Path (inclusion h x) (inclusion h y)) :
    ∃ q : Path x y, (q.map (inclusion h).continuous).Homotopic p := by
  let G : Set I := {t | ∀ c r, 0 < r → ball c r ⊆ U → (p t).val ∈ ball c r →
    ReachableInBall h p t c r}
  have hNear (u : I) : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ ball u δ, v ∈ G ↔ u ∈ G := by
    let c := (p u).val
    obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hU c (p u).property
    let A := (fun v : I => (p v).val) ⁻¹' ball c r
    have hA : IsOpen A := isOpen_ball.preimage (continuous_subtype_val.comp p.continuous)
    have huA : u ∈ A := by
      change c ∈ ball c r
      exact mem_ball_self hr
    obtain ⟨δ,hδ,hAδ⟩ := Metric.isOpen_iff.mp hA u huA
    refine ⟨δ,hδ,fun v hv => ?_⟩
    have hSub (t : I) : ((p.subpath u v) t).val ∈ ball c r := by
      have ht : (p.subpath u v) t ∈ range (p.subpath u v) := mem_range_self t
      rw [Path.range_subpath] at ht
      obtain ⟨w,hw,eq⟩ := ht
      rw [← eq]
      apply hAδ
      have hd : dist w u ≤ dist v u := by
        change dist w.val u.val ≤ dist v.val u.val
        rw [dist_comm w.val u.val,dist_comm v.val u.val]
        exact Real.dist_left_le_of_mem_uIcc hw
      exact hd.trans_lt hv
    have hSub' (t : I) : ((p.subpath v u) t).val ∈ ball c r := by
      rw [← Path.symm_subpath p u v]
      exact hSub _
    constructor
    · intro hV c' r' hr' hB' hu'
      exact advance_to_ball h hFin p hr hB hSub (hV c r hr hB (hAδ hv)) hu'
    · intro hU' c' r' hr' hB' hv'
      exact advance_to_ball h hFin p hr hB hSub' (hU' c r hr hB huA) hv'
  have hOpen : IsOpen G := Metric.isOpen_iff.mpr (fun u hu => by
    obtain ⟨δ,hδ,h⟩ := hNear u
    exact ⟨δ,hδ,fun v hv => (h v hv).mpr hu⟩)
  have hClosed : IsClosed G := isOpen_compl_iff.mp (Metric.isOpen_iff.mpr (fun u hu => by
    obtain ⟨δ,hδ,h⟩ := hNear u
    exact ⟨δ,hδ,fun v hv he => hu ((h v hv).mp he)⟩))
  have hz : (0 : I) ∈ G := by
    intro c r hr hB hP
    let q : Path (p 0) (inclusion h x) := (Path.refl (inclusion h x)).cast p.source rfl
    have hx : (inclusion h x).val ∈ ball c r := by rw [← p.source]; exact hP
    have hp0 : initialSubpath p (0 : I) = (Path.refl (inclusion h x)).cast rfl p.source := by
      ext t
      simp [initialSubpath,Path.subpath_self,p.source]
    refine ⟨x,hx,q,fun t => hx,Path.refl x,?_⟩
    rw [hp0]
    exact append_cast_refl (Path.refl (inclusion h x)) p.source
  have hAll := (show IsClopen G from ⟨hClosed,hOpen⟩).eq_univ ⟨0,hz⟩
  have hOne : (1 : I) ∈ G := hAll.symm ▸ mem_univ _
  let c := (p 1).val
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hU c (p 1).property
  have hc : c ∈ ball c r := mem_ball_self hr
  have hy : y.val ∈ ball c r := by
    change (inclusion h y).val ∈ ball c r
    rw [← p.target]
    exact hc
  let q : Path (p 1) (inclusion h y) := (Path.refl (inclusion h y)).cast p.target rfl
  have hv (t : I) : ((p.subpath 1 1) t).val ∈ ball c r := by
    simpa only [Path.subpath_self, Path.refl_apply] using hc
  obtain ⟨w,hw⟩ := transfer_path_in_ball h hFin p hr hB hv (hOne c r hr hB hc) y hy q (fun t => hy)
  have hp1 : initialSubpath p (1 : I) = p.cast rfl p.target := by
    ext t
    simp [initialSubpath,Path.subpath_zero_one]
  rw [hp1,show q = (Path.refl (inclusion h y)).cast p.target rfl from rfl,append_cast_refl] at hw
  exact ⟨w,Path.Homotopic.Quotient.eq.mp hw.symm⟩

/-- Deleting finitely many points of an open complex plane induces a
surjection on based fundamental groups, in any open coordinates. -/
theorem fundamentalGroup_map_surjective {U V : Set ℂ} (hU : IsOpen U)
    (h : V ⊆ U) (hFin : (U \ V).Finite) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (a : X ≃ₜ U) (b : Y ≃ₜ V)
    (j : C(Y,X)) (hj : ∀ y, (a (j y)).val = (b y).val) (y : Y) :
    Function.Surjective (FundamentalGroup.map j y) := by
  have hj' (z : Y) : a (j z) = inclusion h (b z) := Subtype.ext (hj z)
  intro u
  obtain ⟨p,hu⟩ := Quotient.exists_rep u.toPath
  let p' : Path (inclusion h (b y)) (inclusion h (b y)) :=
    (p.map a.continuous).cast (hj' y).symm (hj' y).symm
  obtain ⟨q,hq⟩ := exists_homotopic_path_avoiding_finite hU h hFin p'
  let r : Path y y := (q.map b.symm.continuous).cast
    (b.symm_apply_apply y).symm (b.symm_apply_apply y).symm
  have hBack : j y = a.symm (inclusion h (b y)) := by
    apply a.injective
    rw [a.apply_symm_apply, hj' y]
  have hLeft : (((q.map (inclusion h).continuous).map a.symm.continuous).cast hBack hBack) =
      r.map j.continuous := by
    ext t
    apply a.injective
    change a (a.symm (inclusion h (q t))) = a (j (b.symm (q t)))
    rw [a.apply_symm_apply,hj',b.apply_symm_apply]
  have hRight : ((p'.map a.symm.continuous).cast hBack hBack) = p := by
    ext t
    exact a.symm_apply_apply (p t)
  let back : C(U,X) := ⟨a.symm,a.symm.continuous⟩
  have hImage := (hq.map back).pathCast hBack hBack
  rw [hLeft,hRight] at hImage
  refine ⟨FundamentalGroup.fromPath (pathClass r),?_⟩
  exact congrArg FundamentalGroup.fromPath ((Path.Homotopic.Quotient.eq.mpr hImage).trans hu)

#print axioms isPathConnected_ball_remove_finite
#print axioms exists_homotopic_path_avoiding_finite
#print axioms fundamentalGroup_map_surjective

end Mumford.ComplexOpenAvoidFinite
