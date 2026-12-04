import MumfordUpstream.CurveFamilyCycleCochainCup
import MumfordUpstream.FiniteCoverCochainTrace
import MumfordUpstream.CurveBettiCochainModel

/-! # The finite-cover surface action before taking Leray cohomology -/

namespace MumfordUpstream.CurveFamilyCochainAction

open CategoryTheory Opposite TopologicalSpace HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular
open MumfordUpstream.CurveFamilyCycleCochainCup MumfordUpstream.FiniteCoverCochainTrace
open MumfordUpstream.CurveBettiCochainModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev pull := @Functor.singularPullback ℚ _ Q

variable {E X C S : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (f : X ⟶ S) (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f)

private abbrev opened {A : TopCat.{0}} (v : A ⟶ S) (U : Opens S) := (Opens.map v).obj U
private abbrev totalOpen (v : E ⟶ X) (U : Opens S) := (Opens.map v).obj (opened f U)

/-- The actual map from the inverse image of a target open to the
corresponding open on the covering curve. -/
def sheetToCurveOpen (U : Opens S) : TopCat.of (totalOpen f p U) ⟶ TopCat.of (opened g U) := by
  let j : totalOpen f p U → opened g U := fun y => by
    refine ⟨q y.val, ?_⟩
    have e : g (q y.val) = f (p y.val) := congrArg (fun u : E ⟶ S => u y.val) h
    change g (q y.val) ∈ U
    exact e.symm ▸ y.property
  exact TopCat.ofHom ⟨j, (q.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

variable (γ : (K E).X 4)

private abbrev localSurface (v : E ⟶ X) (U : Opens S) : (K (TopCat.of (totalOpen f v U))).X 4 :=
  (pull (totalOpen f v U).inclusion').f 4 γ

/-- Pull back from the cover curve, multiply by the genuine surface
cochain, and sum over the finite sheets of the projection to the family. -/
def actionDegree (U : Opens S) (n : ℕ) :
    (K (TopCat.of (opened g U))).X n ⟶ (K (TopCat.of (opened f U))).X (4 + n) :=
  (pull (sheetToCurveOpen f q g h U)).f n ≫
    cupSurface (localSurface f γ p U) n ≫ traceDegree (restrictCover P (opened f U)) (4 + n)

/-- The actual cochain action commutes with the two coboundaries, with
degree difference four. -/
theorem actionDegree_d (hγ : (K E).d 4 5 γ = 0) (U : Opens S) (n : ℕ) :
    actionDegree P f q g h γ U n ≫ (K (TopCat.of (opened f U))).d (4 + n) (4 + (n + 1)) =
      (K (TopCat.of (opened g U))).d n (n + 1) ≫ actionDegree P f q g h γ U (n + 1) := by
  let a := pull (totalOpen f p U).inclusion'
  have hlocal : (K (TopCat.of (totalOpen f p U))).d 4 5 (a.f 4 γ) = 0 := by
    have hs := ConcreteCategory.congr_hom (a.comm 4 5) γ
    change (K (TopCat.of (totalOpen f p U))).d 4 5 (a.f 4 γ) = a.f 5 ((K E).d 4 5 γ) at hs
    rw [hs, hγ, map_zero]
  let V := TopCat.of (opened f U)
  let W := TopCat.of (totalOpen f p U)
  let k := pull (sheetToCurveOpen f q g h U)
  let c := cupSurface (localSurface f γ p U)
  let t := traceDegree (restrictCover P (opened f U))
  have ht : t (4 + n) ≫ (K V).d (4 + n) (4 + (n + 1)) =
      (K W).d (4 + n) (4 + (n + 1)) ≫ t (4 + (n + 1)) :=
    traceDegree_d (restrictCover P (opened f U)) (4 + n)
  have hc : c n ≫ (K W).d (4 + n) (4 + (n + 1)) = (K W).d n (n + 1) ≫ c (n + 1) :=
    cupSurface_d _ hlocal n
  change (k.f n ≫ c n ≫ t (4 + n)) ≫ (K V).d (4 + n) (4 + (n + 1)) =
    (K (TopCat.of (opened g U))).d n (n + 1) ≫ k.f (n + 1) ≫ c (n + 1) ≫ t (4 + (n + 1))
  calc
    _ = k.f n ≫ (c n ≫ (K W).d (4 + n) (4 + (n + 1))) ≫ t (4 + (n + 1)) := by
      simp only [Category.assoc, ht]
    _ = (k.f n ≫ (K W).d n (n + 1)) ≫ c (n + 1) ≫ t (4 + (n + 1)) := by
      rw [hc]
      simp only [Category.assoc]
    _ = _ := by rw [k.comm, Category.assoc]

private abbrev includeOpen {A : TopCat.{0}} {U V : Opens A} (r : U ⟶ V) :=
  (Opens.toTopCat A).map r

/-- The same compact-cocycle formula gives all restrictions on the base,
so the actions are maps of the ordinary singular cochain presheaves. -/
theorem actionDegree_natural {U V : Opens S} (r : U ⟶ V) (n : ℕ) :
    (pull (includeOpen ((Opens.map g).map r))).f n ≫ actionDegree P f q g h γ U n =
      actionDegree P f q g h γ V n ≫ (pull (includeOpen ((Opens.map f).map r))).f (4 + n) := by
  let iC := includeOpen ((Opens.map g).map r)
  let iX := includeOpen ((Opens.map f).map r)
  let iE := includeOpen ((Opens.map p).map ((Opens.map f).map r))
  let qU := sheetToCurveOpen f q g h U
  let qV := sheetToCurveOpen f q g h V
  have hq : qU ≫ iC = iE ≫ qV := by apply TopCat.hom_ext; rfl
  have he : iE ≫ (totalOpen f p V).inclusion' = (totalOpen f p U).inclusion' := rfl
  have hpull : (pull iC).f n ≫ (pull qU).f n = (pull qV).f n ≫ (pull iE).f n := by
    have e := (Functor.singularPullback_comp Q qU iC).symm.trans
      (congrArg pull hq |>.trans (Functor.singularPullback_comp Q iE qV))
    exact congrArg (fun a => a.f n) e
  have hγ : (pull iE).f 4 (localSurface f γ p V) = localSurface f γ p U := by
    have e := Functor.singularPullback_comp Q iE (totalOpen f p V).inclusion'
    rw [he] at e
    exact (ConcreteCategory.congr_hom (congrArg (fun a => a.f 4) e) γ).symm
  have htrace : traceDegree (restrictCover P (opened f V)) (4 + n) ≫ (pull iX).f (4 + n) =
    (pull iE).f (4 + n) ≫ traceDegree (restrictCover P (opened f U)) (4 + n) :=
    congrArg (fun a => a.f (4 + n)) (trace_restrict_map P ((Opens.map f).map r))
  have hcup := cupSurface_natural (localSurface f γ p V) iE n
  change cupSurface (localSurface f γ p V) n ≫ (pull iE).f (4 + n) =
    (pull iE).f n ≫ cupSurface ((pull iE).f 4 (localSurface f γ p V)) n at hcup
  rw [hγ] at hcup
  simp only [actionDegree, Category.assoc]
  change (pull iC).f n ≫ (pull qU).f n ≫ _ = (pull qV).f n ≫
    cupSurface (localSurface f γ p V) n ≫ traceDegree (restrictCover P (opened f V)) (4 + n) ≫ (pull iX).f (4 + n)
  rw [← Category.assoc ((pull iC).f n), hpull, Category.assoc,
    htrace, ← Category.assoc (cupSurface (localSurface f γ p V) n), hcup, Category.assoc]

#print axioms actionDegree_d
#print axioms actionDegree_natural

end

end MumfordUpstream.CurveFamilyCochainAction
