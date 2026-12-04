import MumfordUpstream.BettiPushforward
import MumfordUpstream.ExternalCupKoszul
import OAI.AlgebraicTopology.Cohomology.Singular.Contractible

/-! # Branch Gysin images on the product of curves

A map into the product with one constant coordinate pulls the product of
degree-one classes back to zero. Adjunction then kills its Gysin image
under the middle-degree projector used in §2.1.
-/

namespace Mumford.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory OAI.AlgebraicTopology
open Cohomology.Singular Cohomology.Singular.Functor
open Products.CupCohomology Products.CupCohomologyAlgebra

private abbrev B (T : TopCat.{0}) (j : ℕ) := Basic.singularCohomology (ModuleCat.of ℚ ℚ) T j

private def iteratedCup (T : TopCat.{0}) : (n : ℕ) → (Fin (n + 1) → B T 1) → B T (n + 1)
  | 0, v => v 0
  | n + 1, v => singularCohomologyCup T (n + 1) 1 (iteratedCup T n (Fin.init v)) (v (Fin.last (n + 1)))

private theorem iteratedCup_pullback {T S : TopCat.{0}} (f : T ⟶ S) :
    ∀ (n : ℕ) (v : Fin (n + 1) → B S 1),
      singularCohomologyPullback (ModuleCat.of ℚ ℚ) f (n + 1) (iteratedCup S n v) =
        iteratedCup T n (fun i => singularCohomologyPullback (ModuleCat.of ℚ ℚ) f 1 (v i))
  | 0, _ => rfl
  | n + 1, v => by
    unfold iteratedCup
    rw [Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback,
      iteratedCup_pullback f n (Fin.init v)]
    rfl

private theorem iteratedCup_eq_zero (T : TopCat.{0}) : ∀ (n : ℕ) (v : Fin (n + 1) → B T 1)
    (i : Fin (n + 1)), v i = 0 → iteratedCup T n v = 0
  | 0, v, i, hi => by
    have h : i = 0 := Fin.eq_zero i
    simpa only [iteratedCup, h] using hi
  | n + 1, v, i, hi => by
    revert hi
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro h
      simp only [iteratedCup, h, map_zero]
    · intro h
      have hz := iteratedCup_eq_zero T n (Fin.init v) j h
      simp only [iteratedCup, hz, map_zero, LinearMap.zero_apply]

/-- The five-fold external cup for the five specified projection maps. -/
def fiveFactorCup {P : Variety} (C : Fin 5 → Variety) (pr : ∀ i, P.toOver ⟶ (C i).toOver)
    (v : ∀ i, (C i).rationalCohomology 1) : P.rationalCohomology 5 :=
  iteratedCup (TopCat.of P.analyticSpace) 4 (fun i => pullback (pr i) 1 (v i))

/-- Pullback of the actual five-fold cup applies the specified degree-one
pullback on each factor of the ordered product. -/
theorem fiveFactorCup_pullback {P Q : Variety} (C D : Fin 5 → Variety)
    (pr : ∀ i, P.toOver ⟶ (C i).toOver) (qr : ∀ i, Q.toOver ⟶ (D i).toOver)
    (f : P.toOver ⟶ Q.toOver) (g : ∀ i, (C i).toOver ⟶ (D i).toOver)
    (hf : ∀ i, f ≫ qr i = pr i ≫ g i) (v : ∀ i, (D i).rationalCohomology 1) :
    pullback f 5 (fiveFactorCup D qr v) = fiveFactorCup C pr (fun i => pullback (g i) 1 (v i)) := by
  change singularCohomologyPullback (ModuleCat.of ℚ ℚ) (pointsMap f) 5
    (iteratedCup (TopCat.of Q.analyticSpace) 4 (fun i => pullback (qr i) 1 (v i))) =
    iteratedCup (TopCat.of P.analyticSpace) 4 (fun i => pullback (pr i) 1 (pullback (g i) 1 (v i)))
  rw [iteratedCup_pullback (pointsMap f) 4 (fun i => pullback (qr i) 1 (v i))]
  congr 1
  funext i
  let Pts := OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor
  have h : pointsMap f ≫ pointsMap (qr i) = pointsMap (pr i) ≫ pointsMap (g i) :=
    ((Pts.map_comp f (qr i)).symm.trans (congrArg Pts.map (hf i))).trans (Pts.map_comp (pr i) (g i))
  change (singularCohomologyPullback (ModuleCat.of ℚ ℚ) (pointsMap (qr i)) 1 ≫
      singularCohomologyPullback (ModuleCat.of ℚ ℚ) (pointsMap f) 1) (v i) =
    (singularCohomologyPullback (ModuleCat.of ℚ ℚ) (pointsMap (g i)) 1 ≫
      singularCohomologyPullback (ModuleCat.of ℚ ℚ) (pointsMap (pr i)) 1) (v i)
  rw [← singularCohomologyPullback_comp, ← singularCohomologyPullback_comp, h]

private theorem pullback_one_const {T S : TopCat.{0}} (f : T ⟶ S) (y : S) (hf : ∀ x, f x = y)
    (c : B S 1) : singularCohomologyPullback (ModuleCat.of ℚ ℚ) f 1 c = 0 := by
  let u : T ⟶ TopCat.of Unit := TopCat.ofHom ⟨fun _ => (), continuous_const⟩
  let v : TopCat.of Unit ⟶ S := TopCat.ofHom ⟨fun _ => y, continuous_const⟩
  have hv : u ≫ v = f := by
    ext x
    exact (hf x).symm
  have hz : singularCohomologyPullback (ModuleCat.of ℚ ℚ) v 1 c = 0 :=
    Contractible.singularCohomology_eq_zero_of_contractible (ModuleCat.of ℚ ℚ) (TopCat.of Unit) 1 (by decide) _
  rw [← hv, singularCohomologyPullback_comp, ConcreteCategory.comp_apply, hz]
  exact map_zero (singularCohomologyPullback (ModuleCat.of ℚ ℚ) u 1).hom

theorem fiveFactorCup_pullback_eq_zero {Z P : Variety} (C : Fin 5 → Variety)
    (pr : ∀ i, P.toOver ⟶ (C i).toOver) (f : Z.toOver ⟶ P.toOver) (i : Fin 5)
    (y : (C i).analyticSpace) (hconst : ∀ x, pointsMap (f ≫ pr i) x = y)
    (v : ∀ i, (C i).rationalCohomology 1) : pullback f 5 (fiveFactorCup C pr v) = 0 := by
  change singularCohomologyPullback (ModuleCat.of ℚ ℚ) (pointsMap f) 5
    (iteratedCup (TopCat.of P.analyticSpace) 4 _) = 0
  rw [iteratedCup_pullback (pointsMap f) 4 (fun j => pullback (pr j) 1 (v j))]
  apply iteratedCup_eq_zero _ 4 _ i
  change (singularCohomologyPullback (ModuleCat.of ℚ ℚ) (pointsMap (pr i)) 1 ≫
    singularCohomologyPullback (ModuleCat.of ℚ ℚ) (pointsMap f) 1) (v i) = 0
  have he : pointsMap (f ≫ pr i) = pointsMap f ≫ pointsMap (pr i) := Functor.map_comp _ _ _
  rw [← singularCohomologyPullback_comp, ← he]
  exact pullback_one_const (pointsMap (f ≫ pr i)) y hconst (v i)

/-- The middle projector kills the Gysin image from a branch component
with a fixed curve coordinate, provided its transpose takes values in
the five degree-one Künneth factors. -/
theorem projectedGysin_eq_zero_of_constant_factor {Z P : Variety} (C : Fin 5 → Variety)
    (pr : ∀ i, P.toOver ⟶ (C i).toOver) (f : Z.toOver ⟶ P.toOver) (i : Fin 5)
    (y : (C i).analyticSpace) (hconst : ∀ x, pointsMap (f ≫ pr i) x = y)
    (p : ℕ) (hZ : p + 5 = 2 * Z.complexDimension) (hP : 5 + 5 = 2 * P.complexDimension)
    (proj adjoint : Module.End ℚ (P.rationalCohomology 5))
    (hAdjoint : ∀ a b, pairing P 5 5 hP (proj a) b = pairing P 5 5 hP a (adjoint b))
    (hImage : ∀ b, adjoint b ∈ Submodule.span ℚ (Set.range (fiveFactorCup C pr)))
    (a : Z.rationalCohomology p) : proj (pushforward f p 5 5 hZ hP a) = 0 := by
  have hkill : Submodule.span ℚ (Set.range (fiveFactorCup C pr)) ≤ (pullback f 5).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact LinearMap.mem_ker.mpr (fiveFactorCup_pullback_eq_zero C pr f i y hconst v)
  have hvan (b : P.rationalCohomology 5) : pairing P 5 5 hP (proj (pushforward f p 5 5 hZ hP a)) b = 0 := by
    rw [hAdjoint, pairing_pushforward, LinearMap.mem_ker.mp (hkill (hImage b)), ← pairingLinear_apply, map_zero]
  apply (ConcreteCategory.bijective_of_isIso (P.poincareDuality 5 5 hP).hom).injective
  change (P.poincareDuality 5 5 hP).hom.hom (proj (pushforward f p 5 5 hZ hP a)) =
    (P.poincareDuality 5 5 hP).hom.hom 0
  rw [map_zero]
  apply Module.eval_apply_injective ℚ
  apply LinearMap.ext
  intro φ
  obtain ⟨b, rfl⟩ := (UniversalCoefficient.singularUniversalCoefficientEquiv
    (F := ℚ) (TopCat.of P.analyticSpace) 5).surjective φ
  change pairing P 5 5 hP (proj (pushforward f p 5 5 hZ hP a)) b =
    Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) (TopCat.of P.analyticSpace) 5 b 0
  simpa only [map_zero] using hvan b

#print axioms projectedGysin_eq_zero_of_constant_factor

end

end Mumford.Betti
