import MumfordUpstream.LocalSystemTransportNaturality

/-! A bilinear operation compatible with transport in trivializing
neighborhoods commutes with transport along every path. -/

namespace MumfordUpstream.LocalSystemTransportNaturality

open CategoryTheory TopologicalSpace Set
open Mumford.DeligneIntersectionComplex
open scoped unitInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private abbrev ST {S : TopCat.{0}} (s : S) := rationalStalkFunctor s

variable {S : TopCat.{0}} {L M N : RationalSheaves S}
  (T : LocalSystemPathTransport L) (U : LocalSystemPathTransport M) (V : LocalSystemPathTransport N)
  (m : ∀ s : S, (ST s).obj L → (ST s).obj M → (ST s).obj N)

private def liftedPath {s t : S} (p : Path s t) (W : Opens S)
    (h : range p ⊆ W) (hs : s ∈ W) (ht : t ∈ W) : Path (⟨s,hs⟩ : W) ⟨t,ht⟩ where
  toContinuousMap := ⟨fun u => ⟨p u,h ⟨u,rfl⟩⟩,p.continuous.subtype_mk _⟩
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private abbrev LocalCompatibility :=
  ∀ s : S, ∃ W : Opens S, s ∈ W ∧ ∀ (x y : W) (p : Path.Homotopic.Quotient x y)
      (a : (ST x.val).obj L) (b : (ST x.val).obj M),
    m y.val (T.along (p.map W.inclusion'.hom) a) (U.along (p.map W.inclusion'.hom) b) =
      V.along (p.map W.inclusion'.hom) (m x.val a b)

private theorem subpath_binary_natural (localC : LocalCompatibility T U V m)
    {s t : S} (p : Path s t) (a : (ST (p 0)).obj L) (b : (ST (p 0)).obj M) (v : I) :
    m (p v) (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 v)) a)
      (U.along (Path.Homotopic.Quotient.mk (p.subpath 0 v)) b) =
      V.along (Path.Homotopic.Quotient.mk (p.subpath 0 v)) (m (p 0) a b) := by
  let E : Set I := {v | m (p v) (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 v)) a)
      (U.along (Path.Homotopic.Quotient.mk (p.subpath 0 v)) b) =
      V.along (Path.Homotopic.Quotient.mk (p.subpath 0 v)) (m (p 0) a b)}
  have hNear (u : I) : ∃ r : ℝ, 0 < r ∧ ∀ v ∈ Metric.ball u r, v ∈ E ↔ u ∈ E := by
    obtain ⟨W,hu,hW⟩ := localC (p u)
    obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp (W.isOpen.preimage p.continuous) u hu
    refine ⟨r,hr,fun v hv => ?_⟩
    have hvW := hBall hv
    have hSub : range (p.subpath u v) ⊆ W := by
      rw [Path.range_subpath]
      rintro _ ⟨w,hw,rfl⟩
      apply hBall
      have hdist : dist w u ≤ dist v u := by
        change dist w.val u.val ≤ dist v.val u.val
        rw [dist_comm w.val u.val,dist_comm v.val u.val]
        exact Real.dist_left_le_of_mem_uIcc (by exact hw)
      exact hdist.trans_lt hv
    let q := Path.Homotopic.Quotient.mk (p.subpath u v)
    let qW := Path.Homotopic.Quotient.mk (liftedPath (p.subpath u v) W hSub hu hvW)
    have hq : qW.map W.inclusion'.hom = q := rfl
    have hL := hW ⟨p u,hu⟩ ⟨p v,hvW⟩ qW
      (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) a)
      (U.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) b)
    rw [hq] at hL
    change m (p v) (T.along q (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) a))
      (U.along q (U.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) b)) =
      V.along q (m (p u) (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) a)
        (U.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) b)) at hL
    have hqTrans := Path.Homotopic.mk_subpath_trans_mk_subpath p 0 u v
    have hT : T.along (Path.Homotopic.Quotient.mk (p.subpath 0 v)) a =
        T.along q (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) a) :=
      hqTrans ▸ T.along_trans (Path.Homotopic.Quotient.mk (p.subpath 0 u)) q a
    have hU : U.along (Path.Homotopic.Quotient.mk (p.subpath 0 v)) b =
        U.along q (U.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) b) :=
      hqTrans ▸ U.along_trans (Path.Homotopic.Quotient.mk (p.subpath 0 u)) q b
    have hV : V.along (Path.Homotopic.Quotient.mk (p.subpath 0 v)) (m (p 0) a b) =
        V.along q (V.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) (m (p 0) a b)) :=
      hqTrans ▸ V.along_trans (Path.Homotopic.Quotient.mk (p.subpath 0 u)) q (m (p 0) a b)
    change (m (p v) _ _ = _) ↔ (m (p u) _ _ = _)
    rw [hT,hU,hV,hL]
    exact (V.along q).injective.eq_iff
  have hOpen : IsOpen E := Metric.isOpen_iff.mpr (fun u hu => by
    obtain ⟨r,hr,h⟩ := hNear u
    exact ⟨r,hr,fun v hv => (h v hv).mpr hu⟩)
  have hClosed : IsClosed E := isOpen_compl_iff.mp (Metric.isOpen_iff.mpr (fun u hu => by
    obtain ⟨r,hr,h⟩ := hNear u
    exact ⟨r,hr,fun v hv he => hu ((h v hv).mp he)⟩))
  have h0 : (0 : I) ∈ E := by
    change m (p 0) (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 0)) a)
      (U.along (Path.Homotopic.Quotient.mk (p.subpath 0 0)) b) = _
    rw [Path.subpath_self,Path.Homotopic.Quotient.mk_refl,T.along_refl,U.along_refl]
    exact (V.along_refl (p 0) (m (p 0) a b)).symm
  change v ∈ E
  rw [(show IsClopen E from ⟨hClosed,hOpen⟩).eq_univ ⟨0,h0⟩]
  exact Set.mem_univ v

private theorem binary_transport_cast {s t s' t' : S} (p : Path s t) (hs : s' = s) (ht : t' = t)
    (H : ∀ (a : (ST s').obj L) (b : (ST s').obj M),
      m t' (T.along (Path.Homotopic.Quotient.mk (p.cast hs ht)) a)
        (U.along (Path.Homotopic.Quotient.mk (p.cast hs ht)) b) =
      V.along (Path.Homotopic.Quotient.mk (p.cast hs ht)) (m s' a b))
    (a : (ST s).obj L) (b : (ST s).obj M) :
    m t (T.along (Path.Homotopic.Quotient.mk p) a) (U.along (Path.Homotopic.Quotient.mk p) b) =
      V.along (Path.Homotopic.Quotient.mk p) (m s a b) := by
  subst s'
  subst t'
  exact H a b

theorem binary_transport_natural_of_local (localC : LocalCompatibility T U V m)
    {s t : S} (p : Path.Homotopic.Quotient s t) (a : (ST s).obj L) (b : (ST s).obj M) :
    m t (T.along p a) (U.along p b) = V.along p (m s a b) := by
  induction p using Quotient.inductionOn with
  | h p =>
    apply binary_transport_cast T U V m p p.source p.target _ a b
    intro a b
    simpa only [← Path.subpath_zero_one] using subpath_binary_natural T U V m localC p a b 1

#print axioms binary_transport_natural_of_local

end
end MumfordUpstream.LocalSystemTransportNaturality
