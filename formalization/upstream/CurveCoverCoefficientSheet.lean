import MumfordUpstream.FiniteCoverCochainTrace
import OAI.AlgebraicTopology.Cohomology.Singular.Representatives
import OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality
import OAI.AlgebraicTopology.Products.CupCohomology
import MumfordUpstream.CurveFamilyCycleCochainCup

/-! A degree-zero class selecting one sheet of a finite covering
recovers exactly the restriction to that sheet under cup and trace. -/

namespace MumfordUpstream.CurveCoverCoefficientSheet

open CategoryTheory HomologicalComplex
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.CoveringLifts
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality
open MumfordUpstream.CurveFamilyCycleCochainCup
open OAI.AlgebraicTopology.Products.Cup OAI.AlgebraicTopology.Products.SimplexFaceIdentities
open OAI.AlgebraicTopology.Products.CupCohomology
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev Δ (n : ℕ) : TopCat.{0} := SimplexCategory.toTop.obj ⦋n⦌
private abbrev simplex (X : TopCat.{0}) (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌
private def morph {X : TopCat.{0}} {n : ℕ} (s : simplex X n) : Δ n ⟶ X := s.down
private abbrev ev {X : TopCat.{0}} {n : ℕ} (s : simplex X n) :=
  Coefficients.simplicialEvaluation (TopCat.toSSet.obj X) Q s

local instance simplexSimplyConnected (n : ℕ) : SimplyConnectedSpace (Δ n) := by
  change SimplyConnectedSpace (ULift (Convexity.StdSimplex ℝ (Fin (n + 1))))
  let e : ULift (Convexity.StdSimplex ℝ (Fin (n + 1))) ≃ₜ _ := Homeomorph.ulift
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mpr (by
    let : ContractibleSpace (Convexity.StdSimplex ℝ (Fin (n + 1))) := inferInstance
    infer_instance)

local instance simplexLocallyPathConnected (n : ℕ) : LocallyPathConnectedSpace (Δ n) := by
  change LocallyPathConnectedSpace (ULift (Convexity.StdSimplex ℝ (Fin (n + 1))))
  let S : Set (Fin (n + 1) → ℝ) := {f | (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = 1}
  have h : Set.range (fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) => (t.weights : Fin (n + 1) → ℝ)) = S := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    ext f
    simp [S]
  have hs : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]
  let e : Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ S :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph.trans
      (Homeomorph.setCongr h)
  let : LocallyPathConnectedSpace S := hs.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (Convexity.StdSimplex ℝ (Fin (n + 1))) := e.symm.locallyPathConnectedSpace
  exact (Homeomorph.ulift.symm :
    Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ ULift _).locallyPathConnectedSpace

private def vertex : Δ 0 := Classical.choice (inferInstance : Nonempty (Δ 0))
local instance (C : TopCat.{0}) : DecidableEq C := Classical.decEq C

/-- The ordinary zero cochain with value one on the specified point. -/
def sheetIndicator {C : TopCat.{0}} (c : C) : (K C).X 0 :=
  (Coefficients.degreewiseFunctionIso (TopCat.toSSet.obj C) Q 0).inv
    (fun s => if morph s vertex = c then 1 else 0)

private theorem sheetIndicator_eval {C : TopCat.{0}} (c : C) (s : simplex C 0) :
    ev s (sheetIndicator c) = if morph s vertex = c then 1 else 0 := by
  rw [← Coefficients.degreewiseFunctionIso_hom_apply]
  exact congrFun (ConcreteCategory.congr_hom
    (Coefficients.degreewiseFunctionIso (TopCat.toSSet.obj C) Q 0).inv_hom_id
    (fun s : simplex C 0 => if morph s vertex = c then 1 else 0)) s

variable {E X C : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (q : E ⟶ C) (c : C) (j : X ⟶ E)
  (hp : j ≫ p = 𝟙 X) (hq : ∀ x, q (j x) = c)
  (hUnique : ∀ x e, p e = x → q e = c → e = j x)

include hp hq hUnique in
/-- There is exactly one lifted simplex selected by the cochain. The
finite trace therefore has coefficient one on the chosen sheet. -/
theorem traceDegree_cup_sheetIndicator (n : ℕ) (γ : (K E).X n) :
    traceDegree P n (singularCup E γ ((Functor.singularPullback Q q).f 0 (sheetIndicator c))) =
      (Functor.singularPullback Q j).f n γ := by
  classical
  apply cochain_ext (TopCat.toSSet.obj X) Q
  intro s
  let u : Δ n ⟶ X := s.down
  let d : Lift p u := ⟨u ≫ j, by rw [Category.assoc,hp,Category.comp_id]⟩
  let v := (SimplexCategory.toTop.map (backInclusion n 0)) vertex
  let := liftFintype P s
  change ev s (traceDegree P n (singularCup E γ ((Functor.singularPullback Q q).f 0 (sheetIndicator c)))) =
    ev s ((Functor.singularPullback Q j).f n γ)
  rw [traceDegree_eval]
  have hterm (t : Lift p u) :
      ev (ULift.up t.val : simplex E n)
        (singularCup E γ ((Functor.singularPullback Q q).f 0 (sheetIndicator c))) =
        ev (ULift.up t.val : simplex E n) γ * (if q (t.val v) = c then 1 else 0) := by
    let w : simplex E n := ULift.up t.val
    let w₀ := backFace (TopCat.toSSet.obj E) n 0 w
    rw [show ev w (singularCup E γ ((Functor.singularPullback Q q).f 0 (sheetIndicator c))) =
      ev (frontFace (TopCat.toSSet.obj E) n 0 w) γ *
        ev w₀ ((Functor.singularPullback Q q).f 0 (sheetIndicator c)) from
          evaluation_cup (p := n) (q := 0) _ _ _ _,
      frontFace_zero_right]
    have hP : ev w₀ ((Functor.singularPullback Q q).f 0 (sheetIndicator c)) =
        ev ((TopCat.toSSet.map q).app _ w₀) (sheetIndicator c) :=
      Formulas.evaluation_pullback_apply Q (TopCat.toSSet.map q) (sheetIndicator c) w₀
    rw [hP,sheetIndicator_eval]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_eq_single d]
  · change ev (ULift.up (u ≫ j) : simplex E n) γ * (if q (j (u v)) = c then 1 else 0) = _
    rw [if_pos (hq _),mul_one]
    exact (Formulas.evaluation_pullback_apply Q (TopCat.toSSet.map j) γ s).symm
  · intro t _ ht
    have hne : q (t.val v) ≠ c := by
      intro hc
      apply ht
      apply (liftEvalEquiv p P.covering u v).injective
      apply Subtype.ext
      have hv : p (t.val v) = u v := ConcreteCategory.congr_hom t.property v
      exact hUnique (u v) (t.val v) hv hc
    rw [if_neg hne,mul_zero]
  · simp

/-- On a discrete base the characteristic zero cochain is closed. -/
theorem sheetIndicator_isCocycle {C : TopCat.{0}} [DiscreteTopology C] (c : C) :
    (K C).d 0 1 (sheetIndicator c) = 0 := by
  apply cochain_ext (TopCat.toSSet.obj C) Q
  intro s
  rw [Formulas.evaluation_coboundary_apply,map_zero,Fin.sum_univ_two]
  let t : Δ 1 ⟶ C := s.down
  have h : Set.Subsingleton (Set.range t) :=
    (isPreconnected_range t.hom.continuous).subsingleton
  have hEnd :
      morph ((TopCat.toSSet.obj C).δ 0 s) vertex = morph ((TopCat.toSSet.obj C).δ 1 s) vertex :=
    h (Set.mem_range_self _) (Set.mem_range_self _)
  rw [sheetIndicator_eval,sheetIndicator_eval,hEnd]
  by_cases hEq : morph ((TopCat.toSSet.obj C).δ 1 s) vertex = c <;> simp [hEq]

#print axioms traceDegree_cup_sheetIndicator
#print axioms sheetIndicator_isCocycle

private def sheetCocycle {C : TopCat.{0}} [DiscreteTopology C] (c : C) :
    cochainCocycles (K C) 0 :=
  ⟨sheetIndicator c,(mem_cochainCocycles_iff _ _ _).mpr (sheetIndicator_isCocycle c)⟩

/-- The Betti class of the characteristic function of one point in a
finite discrete parameter fibre. -/
def sheetIndicatorClass {C : TopCat.{0}} [DiscreteTopology C] (c : C) :
    Basic.singularCohomology Q C 0 :=
  cochainClass (K C) 0 (sheetCocycle c)

include hp hq hUnique in
/-- Choosing one point of the covering curve extracts exactly its
surface cycle class from the finite trace on the geometric fibre. -/
theorem traceClass_cup_sheetIndicator [DiscreteTopology C]
    (γ : Basic.singularCohomology Q E 4) :
    homologyMap (trace P) 4
      (singularCohomologyCup E 4 0 γ (Functor.singularCohomologyPullback Q q 0 (sheetIndicatorClass c))) =
    Functor.singularCohomologyPullback Q j 4 γ := by
  obtain ⟨u,rfl⟩ := cochainClass_surjective (K E) 4 γ
  let v := cochainCocycleMap (Functor.singularPullback Q q) 0 (sheetCocycle c)
  have Step :
      cochainClass (K E) 4 (cocycleCupWith (TopCat.toSSet.obj E) (LinearMap.mul ℚ ℚ) 4 0 u v) =
      singularCohomologyCup E 4 0 (cochainClass (K E) 4 u)
        (Functor.singularCohomologyPullback Q q 0 (sheetIndicatorClass c)) := by
    exact (cupSurface_class (X := E) u 0 v).trans (congrArg (singularCohomologyCup E 4 0 (cochainClass (K E) 4 u))
      (cochainClass_naturality (Functor.singularPullback Q q) 0 (sheetCocycle c)).symm)
  rw [← Step]
  change homologyMap (trace P) 4 (cochainClass (K E) 4 _) =
    homologyMap (Functor.singularPullback Q j) 4 (cochainClass (K E) 4 u)
  rw [cochainClass_naturality, cochainClass_naturality]
  apply congrArg (cochainClass (K X) 4)
  apply Subtype.ext
  exact traceDegree_cup_sheetIndicator P q c j hp hq hUnique 4 u.val

#print axioms traceClass_cup_sheetIndicator

end
end MumfordUpstream.CurveCoverCoefficientSheet
