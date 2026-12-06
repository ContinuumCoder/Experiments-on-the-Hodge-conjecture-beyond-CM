import MumfordUpstream.CurveLeraySupport
import MumfordUpstream.BettiPushforward
import MumfordUpstream.CurveTransposeComposition

/-! Deligne's global invariant cycles, hard Lefschetz and movable
ample divisors produce the first correction in the Leray argument. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Products.CupCohomologyAlgebra
open Mumford.Coniveau (Support geometricConiveau supportedCohomology)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def cupAmple (X : Variety) (L : X.rationalCohomology 2) :
    X.rationalCohomology 3 →ₗ[ℚ] X.rationalCohomology 5 :=
  (singularCohomologyCup (R := ℚ) (TopCat.of X.analyticSpace) 3 2).flip L

/-- If the third cohomology is supported on divisors, any ample class
represented up to scale by divisors avoiding the given supports shifts
this cohomology into coniveau two. -/
theorem cupAmple_mem_coniveau_two (X : Variety) (L : X.rationalCohomology 2)
    (hCH : geometricConiveau X 1 3 = ⊤)
    (hMove : ∀ Z : Support X 1, ∃ (D : DimensionCycleSupport X 1) (W : Support X 2),
      Z.points ∩ Set.range D.analyticInclusion ⊆ W.points ∧
      ∃ s : ℚ, s ≠ 0 ∧ D.rationalCycleClass = s • L)
    (x : X.rationalCohomology 3) :
    cupAmple X L x ∈ geometricConiveau X 2 5 := by
  have hx : x ∈ geometricConiveau X 1 3 := by rw [hCH]; trivial
  obtain ⟨Z,hz⟩ := (Mumford.Coniveau.mem_geometricConiveau_iff X 1 3 x).mp hx
  have hzx : x ∈ supportedCohomology X Z.points 3 := by
    rw [Mumford.Coniveau.supportedCohomology_eq_ker, LinearMap.mem_ker]
    exact hz
  obtain ⟨D,W,hProper,s,hs,hD⟩ := hMove Z
  have hCup := Mumford.Coniveau.cup_divisor_mem_geometricConiveau Z D W hProper hzx
  change (singularCohomologyCup (R := ℚ) (TopCat.of X.analyticSpace) 3 2 x) D.rationalCycleClass ∈
    geometricConiveau X 2 5 at hCup
  rw [hD,map_smul] at hCup
  have h := (geometricConiveau X 2 5).smul_mem s⁻¹ hCup
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at h

/-- The fiber restriction of every odd degree-five class is attained by
an odd coniveau-two class. The two invariant-cycle hypotheses express
global restrictions in the local systems on a smooth open of the family. -/
theorem exists_oddConiveauTwo_lift_of_invariantCycles_of_cup {X F : Variety}
    (j : F.toOver ⟶ X.toOver) (L : X.rationalCohomology 2)
    (hardLefschetz : F.rationalCohomology 3 ≃ₗ[ℚ] F.rationalCohomology 5)
    (hNatural : ∀ x, pullback j 5 (cupAmple X L x) = hardLefschetz (pullback j 3 x))
    {ι : Type} (monodromy₃ : ι → Module.End ℚ (F.rationalCohomology 3))
    (monodromy₅ : ι → Module.End ℚ (F.rationalCohomology 5))
    (hMonodromy : ∀ g x, hardLefschetz (monodromy₃ g x) = monodromy₅ g (hardLefschetz x))
    (hInvariant : ∀ g x, monodromy₅ g (pullback j 5 x) = pullback j 5 x)
    (hGlobal : ∀ x, (∀ g, monodromy₃ g x = x) → x ∈ (pullback j 3).range)
    (sign₃ : Module.End ℚ (X.rationalCohomology 3))
    (sign₅ : Module.End ℚ (X.rationalCohomology 5))
    (signFiber₅ : Module.End ℚ (F.rationalCohomology 5))
    (hSquared : ∀ x, sign₃ (sign₃ x) = x)
    (hAmpleSign : ∀ x, sign₅ (cupAmple X L x) = cupAmple X L (sign₃ x))
    (hFiberSign : ∀ x, pullback j 5 (sign₅ x) = signFiber₅ (pullback j 5 x))
    (hCup : ∀ a, cupAmple X L a ∈ geometricConiveau X 2 5)
    (x : X.rationalCohomology 5) (hOdd : sign₅ x = -x) :
    ∃ y ∈ geometricConiveau X 2 5, sign₅ y = -y ∧ pullback j 5 y = pullback j 5 x := by
  let z := hardLefschetz.symm (pullback j 5 x)
  have hz : hardLefschetz z = pullback j 5 x := hardLefschetz.apply_symm_apply _
  have hMon (g : ι) : monodromy₃ g z = z := by
    apply hardLefschetz.injective
    rw [hMonodromy, hz, hInvariant]
  obtain ⟨a,ha⟩ := hGlobal z hMon
  have hA : pullback j 5 (cupAmple X L a) = pullback j 5 x := by
    rw [hNatural, ha, hz]
  have hSignA : pullback j 5 (cupAmple X L (sign₃ a)) = -pullback j 5 x := by
    rw [← hAmpleSign, hFiberSign, hA, ← hFiberSign, hOdd, map_neg]
  let aOdd := (1 / 2 : ℚ) • (a - sign₃ a)
  have hOddA : sign₃ aOdd = -aOdd := by
    simp only [aOdd, map_smul, map_sub, hSquared]
    rw [← smul_neg, neg_sub]
  let y := cupAmple X L aOdd
  refine ⟨y, hCup aOdd, ?_, ?_⟩
  · change sign₅ (cupAmple X L aOdd) = -cupAmple X L aOdd
    rw [hAmpleSign, hOddA, map_neg]
  · change pullback j 5 (cupAmple X L ((1 / 2 : ℚ) • (a - sign₃ a))) = pullback j 5 x
    rw [map_smul, map_sub, map_smul, map_sub, hA, hSignA, sub_neg_eq_add, ← two_smul ℚ,
      smul_smul]
    norm_num

theorem exists_oddConiveauTwo_lift_of_invariantCycles {X F : Variety}
    (j : F.toOver ⟶ X.toOver) (L : X.rationalCohomology 2)
    (hardLefschetz : F.rationalCohomology 3 ≃ₗ[ℚ] F.rationalCohomology 5)
    (hNatural : ∀ x, pullback j 5 (cupAmple X L x) = hardLefschetz (pullback j 3 x))
    {ι : Type} (monodromy₃ : ι → Module.End ℚ (F.rationalCohomology 3))
    (monodromy₅ : ι → Module.End ℚ (F.rationalCohomology 5))
    (hMonodromy : ∀ g x, hardLefschetz (monodromy₃ g x) = monodromy₅ g (hardLefschetz x))
    (hInvariant : ∀ g x, monodromy₅ g (pullback j 5 x) = pullback j 5 x)
    (hGlobal : ∀ x, (∀ g, monodromy₃ g x = x) → x ∈ (pullback j 3).range)
    (sign₃ : Module.End ℚ (X.rationalCohomology 3))
    (sign₅ : Module.End ℚ (X.rationalCohomology 5))
    (signFiber₅ : Module.End ℚ (F.rationalCohomology 5))
    (hSquared : ∀ x, sign₃ (sign₃ x) = x)
    (hAmpleSign : ∀ x, sign₅ (cupAmple X L x) = cupAmple X L (sign₃ x))
    (hFiberSign : ∀ x, pullback j 5 (sign₅ x) = signFiber₅ (pullback j 5 x))
    (hCH : geometricConiveau X 1 3 = ⊤)
    (hMove : ∀ Z : Support X 1, ∃ (D : DimensionCycleSupport X 1) (W : Support X 2),
      Z.points ∩ Set.range D.analyticInclusion ⊆ W.points ∧
      ∃ s : ℚ, s ≠ 0 ∧ D.rationalCycleClass = s • L)
    (x : X.rationalCohomology 5) (hOdd : sign₅ x = -x) :
    ∃ y ∈ geometricConiveau X 2 5, sign₅ y = -y ∧ pullback j 5 y = pullback j 5 x :=
  exists_oddConiveauTwo_lift_of_invariantCycles_of_cup j L hardLefschetz hNatural
    monodromy₃ monodromy₅ hMonodromy hInvariant hGlobal sign₃ sign₅ signFiber₅ hSquared hAmpleSign
    hFiberSign (cupAmple_mem_coniveau_two X L hCH hMove) x hOdd

#print axioms exists_oddConiveauTwo_lift_of_invariantCycles_of_cup

/-- The operator used for the invariant-cycle correction is the cup
operator for the restricted divisor on every scheme fiber. -/
theorem pullback_cupAmple {X Y : Variety} (f : Y.toOver ⟶ X.toOver)
    (L : X.rationalCohomology 2) (x : X.rationalCohomology 3) :
    pullback f 5 (cupAmple X L x) = cupAmple Y (pullback f 2 L) (pullback f 3 x) := by
  exact OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback
    (pointsMap f) 3 2 x L

/-- An algebraic involution preserving the ample class supplies the
sign compatibility of the invariant-cycle correction. -/
theorem exists_oddConiveauTwo_lift_of_geometricInvolution_of_cup {X F : Variety}
    (j : F.toOver ⟶ X.toOver) (r : X.toOver ⟶ X.toOver) (rF : F.toOver ⟶ F.toOver)
    (hInv : r ≫ r = 𝟙 _) (hj : j ≫ r = rF ≫ j)
    (L : X.rationalCohomology 2) (hL : pullback r 2 L = L)
    (hardLefschetz : F.rationalCohomology 3 ≃ₗ[ℚ] F.rationalCohomology 5)
    (hLefschetz : ∀ x, hardLefschetz x = cupAmple F (pullback j 2 L) x)
    {ι : Type} (monodromy₃ : ι → Module.End ℚ (F.rationalCohomology 3))
    (monodromy₅ : ι → Module.End ℚ (F.rationalCohomology 5))
    (hMonodromy : ∀ g x, hardLefschetz (monodromy₃ g x) = monodromy₅ g (hardLefschetz x))
    (hInvariant : ∀ g x, monodromy₅ g (pullback j 5 x) = pullback j 5 x)
    (hGlobal : ∀ x, (∀ g, monodromy₃ g x = x) → x ∈ (pullback j 3).range)
    (hCup : ∀ a, cupAmple X L a ∈ geometricConiveau X 2 5)
    (x : X.rationalCohomology 5) (hOdd : pullback r 5 x = -x) :
    ∃ y ∈ geometricConiveau X 2 5, pullback r 5 y = -y ∧ pullback j 5 y = pullback j 5 x := by
  apply exists_oddConiveauTwo_lift_of_invariantCycles_of_cup j L hardLefschetz _
    monodromy₃ monodromy₅ hMonodromy hInvariant hGlobal (pullback r 3) (pullback r 5)
    (pullback rF 5) _ _ _ hCup x hOdd
  · intro y
    rw [pullback_cupAmple, hLefschetz]
  · intro y
    rw [pullback_comp_eval, hInv]
    let F₀ := Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) 3
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (F₀.map_id (Opposite.op X.toOver))) y
  · intro y
    rw [pullback_cupAmple, hL]
  · intro y
    rw [pullback_comp_eval, hj, ← pullback_comp_eval]

theorem exists_oddConiveauTwo_lift_of_geometricInvolution {X F : Variety}
    (j : F.toOver ⟶ X.toOver) (r : X.toOver ⟶ X.toOver) (rF : F.toOver ⟶ F.toOver)
    (hInv : r ≫ r = 𝟙 _) (hj : j ≫ r = rF ≫ j)
    (L : X.rationalCohomology 2) (hL : pullback r 2 L = L)
    (hardLefschetz : F.rationalCohomology 3 ≃ₗ[ℚ] F.rationalCohomology 5)
    (hLefschetz : ∀ x, hardLefschetz x = cupAmple F (pullback j 2 L) x)
    {ι : Type} (monodromy₃ : ι → Module.End ℚ (F.rationalCohomology 3))
    (monodromy₅ : ι → Module.End ℚ (F.rationalCohomology 5))
    (hMonodromy : ∀ g x, hardLefschetz (monodromy₃ g x) = monodromy₅ g (hardLefschetz x))
    (hInvariant : ∀ g x, monodromy₅ g (pullback j 5 x) = pullback j 5 x)
    (hGlobal : ∀ x, (∀ g, monodromy₃ g x = x) → x ∈ (pullback j 3).range)
    (hCH : geometricConiveau X 1 3 = ⊤)
    (hMove : ∀ Z : Support X 1, ∃ (D : DimensionCycleSupport X 1) (W : Support X 2),
      Z.points ∩ Set.range D.analyticInclusion ⊆ W.points ∧
      ∃ s : ℚ, s ≠ 0 ∧ D.rationalCycleClass = s • L)
    (x : X.rationalCohomology 5) (hOdd : pullback r 5 x = -x) :
    ∃ y ∈ geometricConiveau X 2 5, pullback r 5 y = -y ∧ pullback j 5 y = pullback j 5 x :=
  exists_oddConiveauTwo_lift_of_geometricInvolution_of_cup j r rF hInv hj L hL hardLefschetz
    hLefschetz monodromy₃ monodromy₅ hMonodromy hInvariant hGlobal
    (cupAmple_mem_coniveau_two X L hCH hMove) x hOdd

#print axioms exists_oddConiveauTwo_lift_of_geometricInvolution_of_cup

end
end Mumford.Betti
