import MumfordUpstream.LocalSystemPathTransport
import Mumford.LocalSystemKernel
import Mathlib.Topology.Subpath
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! A compatibility of transport on trivializing opens extends to
every path, by connectedness of the parameter interval. -/

namespace MumfordUpstream.LocalSystemTransportNaturality

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Opposite TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.LocalSystemKernel Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream.CurveProjectiveHilbertFamilies
open scoped unitInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev ST {S : TopCat.{0}} (s : S) := rationalStalkFunctor s

theorem quotientMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {s t : X} (p : Path.Homotopic.Quotient s t) (f : C(X,Y)) (g : C(Y,Z)) :
    (p.map f).map g = p.map (g.comp f) := by
  induction p using Quotient.inductionOn
  rfl

private theorem quotientMap_trans {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s t u : X} (p : Path.Homotopic.Quotient s t) (q : Path.Homotopic.Quotient t u) (f : C(X,Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Quotient.inductionOn with
  | h p =>
    induction q using Quotient.inductionOn with
    | h q => exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q f.continuous)

private def pathInOpen {S : TopCat.{0}} {s t : S} (p : Path s t) (V : Opens S)
    (h : range p ⊆ V) (hs : s ∈ V) (ht : t ∈ V) : Path (⟨s,hs⟩ : V) ⟨t,ht⟩ where
  toContinuousMap := ⟨fun u => ⟨p u,h ⟨u,rfl⟩⟩,p.continuous.subtype_mk _⟩
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private theorem pathInOpen_class {S : TopCat.{0}} {s t : S} (p : Path s t) (V : Opens S)
    (h : range p ⊆ V) (hs : s ∈ V) (ht : t ∈ V) :
    (Path.Homotopic.Quotient.mk (pathInOpen p V h hs ht)).map V.inclusion'.hom =
      Path.Homotopic.Quotient.mk p := by
  rfl

variable {S Y : TopCat.{0}} (b : C(S,Y))
  {L : RationalSheaves S} {M : RationalSheaves Y}
  (T : LocalSystemPathTransport L) (T' : LocalSystemPathTransport M)
  (e : ∀ s : S, (ST s).obj L →ₗ[ℚ] (ST (b s)).obj M)

/-- Local compatibility is stated using the actual path in an open.
This formulation covers a local-system morphism and the inclusion of
an open subspace. -/
def LocallyNaturalTransport : Prop :=
  ∀ s : S, ∃ U : Opens S, s ∈ U ∧ ∀ (x y : U) (p : Path.Homotopic.Quotient x y)
    (a : (ST x.val).obj L),
      e y.val (T.along (p.map U.inclusion'.hom) a) =
        T'.along ((p.map U.inclusion'.hom).map b) (e x.val a)

private theorem transport_subpath_natural (localC : LocallyNaturalTransport b T T' e)
    {s t : S} (p : Path s t) (a : (ST (p 0)).obj L) :
    ∀ v : I, e (p v) (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 v)) a) =
      T'.along ((Path.Homotopic.Quotient.mk (p.subpath 0 v)).map b) (e (p 0) a) := by
  let E : Set I := {v | e (p v) (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 v)) a) =
    T'.along ((Path.Homotopic.Quotient.mk (p.subpath 0 v)).map b) (e (p 0) a)}
  have hNear (u : I) : ∃ r : ℝ, 0 < r ∧ ∀ v ∈ Metric.ball u r, v ∈ E ↔ u ∈ E := by
    obtain ⟨U,hu,hU⟩ := localC (p u)
    obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp (U.isOpen.preimage p.continuous) u hu
    refine ⟨r,hr,fun v hv => ?_⟩
    have hvU : p v ∈ U := hBall hv
    have hSub : range (p.subpath u v) ⊆ U := by
      rw [Path.range_subpath]
      rintro _ ⟨w,hw,rfl⟩
      apply hBall
      have hdist : dist w u ≤ dist v u := by
        change dist w.val u.val ≤ dist v.val u.val
        rw [dist_comm w.val u.val,dist_comm v.val u.val]
        exact Real.dist_left_le_of_mem_uIcc (by exact hw)
      exact hdist.trans_lt hv
    let q := Path.Homotopic.Quotient.mk (p.subpath u v)
    let qU := Path.Homotopic.Quotient.mk (pathInOpen (p.subpath u v) U hSub hu hvU)
    have hq : qU.map U.inclusion'.hom = q := pathInOpen_class (p.subpath u v) U hSub hu hvU
    have hL := hU ⟨p u,hu⟩ ⟨p v,hvU⟩ qU (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) a)
    rw [hq] at hL
    change e (p v) (T.along q (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) a)) =
      T'.along (q.map b) (e (p u) (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) a)) at hL
    have hqTrans := Path.Homotopic.mk_subpath_trans_mk_subpath p 0 u v
    have h0 : T.along (Path.Homotopic.Quotient.mk (p.subpath 0 v)) a =
        T.along q (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) a) :=
      hqTrans ▸ T.along_trans (Path.Homotopic.Quotient.mk (p.subpath 0 u)) q a
    have h1 : T'.along ((Path.Homotopic.Quotient.mk (p.subpath 0 v)).map b) (e (p 0) a) =
        T'.along (q.map b) (T'.along ((Path.Homotopic.Quotient.mk (p.subpath 0 u)).map b) (e (p 0) a)) := by
      rw [← hqTrans, quotientMap_trans]
      exact T'.along_trans _ _ _
    change (e (p v) (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 v)) a) = _) ↔
      (e (p u) (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 u)) a) = _)
    rw [h0,h1,hL]
    exact (T'.along (q.map b)).injective.eq_iff
  have hOpen : IsOpen E := Metric.isOpen_iff.mpr (fun u hu => by
    obtain ⟨r,hr,h⟩ := hNear u
    exact ⟨r,hr,fun v hv => (h v hv).mpr hu⟩)
  have hClosed : IsClosed E := isOpen_compl_iff.mp (Metric.isOpen_iff.mpr (fun u hu => by
    obtain ⟨r,hr,h⟩ := hNear u
    exact ⟨r,hr,fun v hv he => hu ((h v hv).mp he)⟩))
  have hz : (0 : I) ∈ E := by
    change e (p 0) (T.along (Path.Homotopic.Quotient.mk (p.subpath 0 0)) a) = _
    rw [Path.subpath_self,Path.Homotopic.Quotient.mk_refl,T.along_refl]
    exact (T'.along_refl (b (p 0)) (e (p 0) a)).symm
  intro v
  change v ∈ E
  rw [(show IsClopen E from ⟨hClosed,hOpen⟩).eq_univ ⟨0,hz⟩]
  exact Set.mem_univ v

private theorem transport_cast_natural {s t s' t' : S} (p : Path s t) (hs : s' = s) (ht : t' = t)
    (h : ∀ a, e t' (T.along (Path.Homotopic.Quotient.mk (p.cast hs ht)) a) =
      T'.along ((Path.Homotopic.Quotient.mk (p.cast hs ht)).map b) (e s' a))
    (a : (ST s).obj L) :
    e t (T.along (Path.Homotopic.Quotient.mk p) a) =
      T'.along ((Path.Homotopic.Quotient.mk p).map b) (e s a) := by
  subst s'
  subst t'
  exact h a

theorem transport_natural_of_local (localC : LocallyNaturalTransport b T T' e)
    {s t : S} (p : Path.Homotopic.Quotient s t) (a : (ST s).obj L) :
    e t (T.along p a) = T'.along (p.map b) (e s a) := by
  induction p using Quotient.inductionOn with
  | h p =>
    apply transport_cast_natural b T T' e p p.source p.target _ a
    intro a₀
    simpa only [← Path.subpath_zero_one] using transport_subpath_natural b T T' e localC p a₀ 1

section Morphism

variable {A : TopCat.{0}} [LocallyConnectedSpace A] {F G : RationalSheaves A}
  (u : F ⟶ G) (hF : HasLocalGermBasis F) (hG : HasLocalGermBasis G)
  (T₀ : LocalSystemPathTransport F) (T₁ : LocalSystemPathTransport G)
  (h₀ : IsLocalSectionTransport T₀) (h₁ : IsLocalSectionTransport T₁)

omit [LocallyConnectedSpace A] in
private theorem quotientMap_id {s t : A} (p : Path.Homotopic.Quotient s t) :
    p.map (ContinuousMap.id A) = p := by
  induction p using Quotient.inductionOn
  rfl

include hF hG h₀ h₁ in
/-- Parallel transport of actual sheaf germs commutes with every
morphism of rational local systems. -/
theorem transport_natural_morphism {s t : A} (p : Path.Homotopic.Quotient s t)
    (a : (ST s).obj F) :
    (ST t).map u (T₀.along p a) = T₁.along p ((ST s).map u a) := by
  have hC : LocallyNaturalTransport (ContinuousMap.id A) T₀ T₁ (fun x => ((ST x).map u).hom) := by
    intro x
    obtain ⟨V,hV,_,hBoth⟩ := commonGermBasis hF hG x ⊤ (by trivial)
    have hFI (y : A) (hy : y ∈ V) : IsIso (germ F.obj V y hy) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (hBoth y hy).1
    have hGI (y : A) (hy : y ∈ V) : IsIso (germ G.obj V y hy) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (hBoth y hy).2
    refine ⟨V,hV,fun y z q b => ?_⟩
    obtain ⟨v,rfl⟩ := (hBoth y.val y.property).1.surjective b
    have germComm (w : V) :
        (ST w.val).map u (germ F.obj V w.val w.property v) =
          germ G.obj V w.val w.property (u.hom.app (op V) v) :=
      stalkFunctor_map_germ_apply V w.val w.property u.hom v
    change (ST z.val).map u (T₀.along (q.map V.inclusion'.hom) (germ F.obj V y.val y.property v)) =
      T₁.along ((q.map V.inclusion'.hom).map (ContinuousMap.id A))
        ((ST y.val).map u (germ F.obj V y.val y.property v))
    rw [quotientMap_id, h₀ V hFI y z q v, germComm z, germComm y]
    exact (h₁ V hGI y z q (u.hom.app (op V) v)).symm
  have hh := transport_natural_of_local (ContinuousMap.id A) T₀ T₁ (fun x => ((ST x).map u).hom) hC p a
  change (ST t).map u (T₀.along p a) = T₁.along (p.map (ContinuousMap.id A)) ((ST s).map u a) at hh
  rwa [quotientMap_id] at hh

end Morphism

#print axioms transport_natural_of_local
#print axioms transport_natural_morphism

end
end MumfordUpstream.LocalSystemTransportNaturality
