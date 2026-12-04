import MumfordUpstream.FiniteCoverTraceBaseChange
import MumfordUpstream.FiberBettiStalk
import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular

/-! # Restriction of the ordinary surface action to each actual fibre -/

namespace MumfordUpstream.CurveSurfaceActionFiber

open CategoryTheory Limits TopologicalSpace
open Mumford.FiberBettiStalk
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.FiniteCoverTraceBaseChange
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev cohom (T : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q T n
private abbrev pull := @Functor.singularCohomologyPullback ℚ _ Q

private abbrev inclusion {T S : TopCat.{0}} (f : T ⟶ S) (s : S) : fiberSpace f s ⟶ T :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

variable {E X S : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p) (f : X ⟶ S) (s : S)

/-- Projection of the actual fibre of the composite onto the actual fibre
of the family. -/
def fiberProjection : fiberSpace (p ≫ f) s ⟶ fiberSpace f s :=
  TopCat.ofHom ⟨fun x => ⟨p x.val, x.property⟩, (p.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem fiberProjection_square :
    IsPullback (inclusion (p ≫ f) s) (fiberProjection (p := p) f s) p (inclusion f s) := by
  let a := inclusion (p ≫ f) s
  let b := fiberProjection (p := p) f s
  let c := inclusion f s
  have h : a ≫ p = b ≫ c := by
    apply TopCat.ext
    intro _
    rfl
  refine ⟨⟨h⟩, ⟨PullbackCone.IsLimit.mk _ (fun T => ?_) ?_ ?_ ?_⟩⟩
  · let e (t : T.pt) : f (p (T.fst t)) = s := by
      have ht := congrArg (fun v : T.pt ⟶ X => v t) T.condition
      change p (T.fst t) = (T.snd t).val at ht
      rw [ht]
      exact (T.snd t).property
    exact TopCat.ofHom ⟨fun t => ⟨T.fst t, e t⟩, T.fst.hom.continuous.subtype_mk _⟩
  · intro T
    apply TopCat.ext
    intro _
    rfl
  · intro T
    apply TopCat.ext
    intro t
    apply Subtype.ext
    exact congrArg (fun v : T.pt ⟶ X => v t) T.condition
  · intro T u hu hv
    apply TopCat.ext
    intro t
    apply Subtype.ext
    exact congrArg (fun v : T.pt ⟶ E => v t) hu

include P in
/-- The genuine map over a single fibre is the restriction of the finite
cover to the corresponding closed subset of the base. -/
theorem fiberCover : FiniteCover (fiberProjection (p := p) f s) where
  covering := P.covering.restrictPreimage ({x : X | f x = s})
  finiteFiber y := by
    let : Finite {e : E // p e = y.val} := P.finiteFiber _
    let m : {e : fiberSpace (p ≫ f) s // fiberProjection (p := p) f s e = y} →
        {e : E // p e = y.val} := fun e => ⟨e.val.val, congrArg Subtype.val e.property⟩
    exact Finite.of_injective m (fun a b h => Subtype.ext (Subtype.ext
      (congrArg (fun x : {e : E // p e = y.val} => x.val) h)))

/-- Projected Betti classes restrict to the actual fibre, with the same
finite-cover trace as is obtained by restricting the original class. -/
theorem trace_restrict_fiber (n : ℕ) :
    HomologicalComplex.homologyMap (trace P) n ≫ pull (inclusion f s) n =
      pull (inclusion (p ≫ f) s) n ≫ HomologicalComplex.homologyMap (trace (fiberCover P f s)) n :=
  cohomology_trace_baseChange (fiberProjection_square f s) P (fiberCover P f s) n

variable {C : TopCat.{0}} (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f)

private def fiberCurveMap : fiberSpace (p ≫ f) s ⟶ fiberSpace g s :=
  TopCat.ofHom ⟨fun x => ⟨q x.val, (congrArg (fun v : E ⟶ S => v x.val) h).trans x.property⟩,
    (q.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- For the actual relative surface class, pullback, cup and trace give
the same map on an actual fibre by restriction from the whole family. -/
theorem surfaceAction_restrict_fiber (n : ℕ) (γ : cohom E 4) (a : cohom C n) :
    pull (inclusion f s) (4+n) (HomologicalComplex.homologyMap (trace P) (4+n)
      (singularCohomologyCup E 4 n γ (pull q n a))) =
    HomologicalComplex.homologyMap (trace (fiberCover P f s)) (4+n)
      (singularCohomologyCup (fiberSpace (p ≫ f) s) 4 n (pull (inclusion (p ≫ f) s) 4 γ)
        (pull (fiberCurveMap f s q g h) n (pull (inclusion g s) n a))) := by
  have ht := ConcreteCategory.congr_hom (trace_restrict_fiber P f s (4+n))
    (singularCohomologyCup E 4 n γ (pull q n a))
  simp only [ConcreteCategory.comp_apply] at ht
  rw [ht, OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback]
  congr 1
  apply congrArg (singularCohomologyCup (fiberSpace (p ≫ f) s) 4 n (pull (inclusion (p ≫ f) s) 4 γ))
  have t : inclusion (p ≫ f) s ≫ q = fiberCurveMap f s q g h ≫ inclusion g s := by
    apply TopCat.ext
    intro _
    rfl
  have e := (Functor.singularCohomologyPullback_comp Q (inclusion (p ≫ f) s) q n).symm.trans
    ((congrArg (fun z => pull z n) t).trans (Functor.singularCohomologyPullback_comp Q (fiberCurveMap f s q g h) (inclusion g s) n))
  exact ConcreteCategory.congr_hom e a

#print axioms trace_restrict_fiber
#print axioms surfaceAction_restrict_fiber

end

end MumfordUpstream.CurveSurfaceActionFiber
