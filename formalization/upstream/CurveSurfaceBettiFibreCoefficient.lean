import MumfordUpstream.CurveSurfaceBettiPresheaf
import MumfordUpstream.CurveSurfaceActionFiber
import MumfordUpstream.RelativeSupportPullback

/-! Restriction of the coefficient map to the actual fibre, with the
specified sheet trace. -/

namespace MumfordUpstream.CurveSurfaceBettiPresheaf

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open TopCat.Presheaf
open Mumford.FiberBettiStalk MumfordUpstream.RelativeSupportPullback
open MumfordUpstream.CurveFamilyCochainAction MumfordUpstream.CurveSurfaceActionCocycles
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.FiniteCoverTraceBaseChange
open MumfordUpstream.CurveSurfaceActionFiber
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev pull := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev XU {X S : TopCat.{0}} (f : X ⟶ S) (U : Opens S) := (Opens.map f).obj U

variable {E X C S : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (f : X ⟶ S) (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f) (s : S)

private def i {Y : TopCat.{0}} (u : Y ⟶ S) : fiberSpace u s ⟶ Y :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
private abbrev j {Y : TopCat.{0}} (u : Y ⟶ S) (U : Opens S) (hs : s ∈ U) := fiberToOpen u s U hs

private def fibreToCurve : fiberSpace (p ≫ f) s ⟶ fiberSpace g s :=
  TopCat.ofHom ⟨fun x => ⟨q x.val, (congrArg (fun v : E ⟶ S => v x.val) h).trans x.property⟩,
    (q.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- On a fibre the same cup product uses the restriction of the actual
surface cohomology class, followed by the trace on the actual cover. -/
def surfaceBettiFibreAction (γ : Basic.singularCohomology Q E 4) (n : ℕ) :
    Basic.singularCohomology Q (fiberSpace g s) n ⟶ Basic.singularCohomology Q (fiberSpace f s) (4+n) :=
  pull (fibreToCurve f q g h s) n ≫
    ModuleCat.ofHom (singularCohomologyCup (fiberSpace (p ≫ f) s) 4 n (pull (i s (p ≫ f)) 4 γ)) ≫
    homologyMap (trace (fiberCover P f s)) (4+n)

variable (U : Opens S) (hs : s ∈ U)

private abbrev W := (Opens.map p).obj (XU f U)
private abbrev pU := (Opens.map p).obj (XU f U) |>.inclusion'
private abbrev P' := restrictCover P (XU f U)

private def fibreToRestrictedCover : fiberSpace (p ≫ f) s ⟶ TopCat.of (W (p := p) f U) :=
  TopCat.ofHom ⟨fun x => ⟨x.val, (j s f U hs (fiberProjection (p := p) f s x)).property⟩,
    continuous_subtype_val.subtype_mk _⟩

private theorem fibreToRestrictedCover_isPullback :
    IsPullback (fibreToRestrictedCover (p := p) f s U hs) (fiberProjection (p := p) f s)
      (inverseImageOpenMap p (XU f U)) (j s f U hs) := by
  let u := fibreToRestrictedCover (p := p) f s U hs
  let v := fiberProjection (p := p) f s
  let r := inverseImageOpenMap p (XU f U)
  let w := j s f U hs
  have hcomm : u ≫ r = v ≫ w := by
    apply TopCat.ext
    intro x
    rfl
  apply IsPullback.of_isLimit' ⟨hcomm⟩
  apply PullbackCone.isLimitAux'
  intro T
  have hx (x : T.pt) : f (p (T.fst x).val) = s := by
    have ht := congrArg (fun z : T.pt ⟶ TopCat.of (XU f U) => Subtype.val (z x)) T.condition
    change p (T.fst x).val = (T.snd x).val at ht
    exact (congrArg (fun y : X => f y) ht).trans (T.snd x).property
  let l : T.pt ⟶ fiberSpace (p ≫ f) s := TopCat.ofHom
    ⟨fun x => ⟨(T.fst x).val,hx x⟩, (continuous_subtype_val.comp T.fst.hom.continuous).subtype_mk _⟩
  refine ⟨l, ?_, ?_, fun {m} h₁ _ => ?_⟩
  · apply TopCat.ext
    intro x
    rfl
  · apply TopCat.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun z : T.pt ⟶ TopCat.of (XU f U) => Subtype.val (z x)) T.condition
  · apply TopCat.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun z : T.pt ⟶ TopCat.of (W (p := p) f U) => Subtype.val (z x)) h₁

/-- Every local coefficient germ restricts to the same finite trace on
the geometric fibre. The source can select any individual sheet. -/
theorem surfaceBettiOpenAction_restrict_fibre (γ : cochainCocycles (K E) 4) (n : ℕ)
    (a : Basic.singularCohomology Q (TopCat.of (XU g U)) n) :
    pull (j s f U hs) (4+n) (surfaceBettiOpenAction P f q g h γ U n a) =
      surfaceBettiFibreAction P f q g h s (cochainClass _ 4 γ) n (pull (j s g U hs) n a) := by
  obtain ⟨v,hv⟩ := cochainClass_surjective (K (TopCat.of (XU g U))) n a
  let u := fibreToRestrictedCover (p := p) f s U hs
  let c := cochainClass (K E) 4 γ
  let b := singularCohomologyCup (TopCat.of (W (p := p) f U)) 4 n
    (pull (pU (p := p) f U) 4 c) (pull (sheetToCurveOpen f q g h U) n a)
  have htr := ConcreteCategory.congr_hom
    (cohomology_trace_baseChange (fibreToRestrictedCover_isPullback f s U hs) (P' P f U) (fiberCover P f s) (4+n)) b
  have hc₀ : u ≫ pU (p := p) f U = i s (p ≫ f) := by
    apply TopCat.ext
    intro x
    rfl
  have hc₁ : u ≫ sheetToCurveOpen f q g h U = fibreToCurve f q g h s ≫ j s g U hs := by
    apply TopCat.ext
    intro x
    rfl
  have c₀ := ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q u (pU (p := p) f U) 4) c
  have c₁ := ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q u (sheetToCurveOpen f q g h U) n) a
  have c₂ := ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q
    (fibreToCurve f q g h s) (j s g U hs) n) a
  rw [hc₀] at c₀
  rw [hc₁] at c₁
  simp only [ConcreteCategory.comp_apply] at c₀ c₁ c₂
  have ht : surfaceBettiOpenAction P f q g h γ U n a = homologyMap (trace (P' P f U)) (4+n) b := by
    rw [← hv, surfaceBettiOpenAction_cochainClass, surfaceActionCocycle_class]
    unfold b
    rw [hv]
  rw [ht]
  change pull (j s f U hs) (4+n) (homologyMap (trace (P' P f U)) (4+n) b) = _
  exact htr.trans (by
    change homologyMap (trace (fiberCover P f s)) (4+n) (pull u (4+n) b) =
      homologyMap (trace (fiberCover P f s)) (4+n)
        (singularCohomologyCup (fiberSpace (p ≫ f) s) 4 n (pull (i s (p ≫ f)) 4 c)
          (pull (fibreToCurve f q g h s) n (pull (j s g U hs) n a)))
    apply congrArg (homologyMap (trace (fiberCover P f s)) (4+n))
    unfold b
    rw [OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback]
    exact congrArg₂ (fun x y => singularCohomologyCup (fiberSpace (p ≫ f) s) 4 n x y)
      c₀.symm (c₁.symm.trans c₂))

/-- The Betti coefficient morphism at a stalk has the actual fibre
formula, including the restrictions of the individual surface classes. -/
theorem surfaceBettiStalk_restrict_fibre (γ : cochainCocycles (K E) 4) (n : ℕ) :
    (stalkFunctor (ModuleCat.{0} ℚ) s).map (surfaceBettiPresheafAction P f q g h γ n) ≫
      stalkToFiberBetti f s (4+n) =
    stalkToFiberBetti g s n ≫ surfaceBettiFibreAction P f q g h s (cochainClass _ 4 γ) n := by
  let η := surfaceBettiPresheafAction P f q g h γ n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  obtain ⟨U,hs,b,rfl⟩ := (fiberBettiPresheaf g n).exists_germ_eq a
  have he := stalkFunctor_map_germ_apply U s hs η b
  simp only [ConcreteCategory.comp_apply]
  change stalkToFiberBetti f s (4+n) (((stalkFunctor (ModuleCat.{0} ℚ) s).map η)
      ((fiberBettiPresheaf g n).germ U s hs b)) = _
  rw [he]
  exact (ConcreteCategory.congr_hom (germ_stalkToFiberBetti f s (4+n) U hs) (η.app (op U) b)).trans
    ((surfaceBettiOpenAction_restrict_fibre P f q g h s U hs γ n b).trans
      (congrArg (surfaceBettiFibreAction P f q g h s (cochainClass _ 4 γ) n)
        (ConcreteCategory.congr_hom (germ_stalkToFiberBetti g s n U hs) b).symm))

#print axioms surfaceBettiOpenAction_restrict_fibre
#print axioms surfaceBettiStalk_restrict_fibre

end
end MumfordUpstream.CurveSurfaceBettiPresheaf
