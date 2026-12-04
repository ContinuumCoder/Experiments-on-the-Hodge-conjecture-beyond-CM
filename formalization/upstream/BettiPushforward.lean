import OAI.AlgebraicGeometry.Betti.ProjectiveCohomology
import OAI.AlgebraicTopology.Duality.Poincare.Manifold
import OAI.AlgebraicTopology.Products.CapTranspose

/-! # Betti pushforward in arbitrary degree

Capping with the orientation classes, pushing homology, and applying inverse
Poincaré duality give the pushforward on actual projective Betti cohomology.
The same construction works in odd and even cohomological degrees.
-/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Duality.Poincare

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev Variety := Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety

abbrev pointsMap {X Y : Variety} (f : X.toOver ⟶ Y.toOver) :
    TopCat.of X.analyticSpace ⟶ TopCat.of Y.analyticSpace :=
  ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor.map f

abbrev pullback {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (n : ℕ) :
    Y.rationalCohomology n →ₗ[ℚ] X.rationalCohomology n :=
  (OAI.AlgebraicGeometry.Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) n f).hom

/-- On the indicated degrees the proper Betti pushforward is conjugate to the
ordinary singular homology pushforward. -/
def pushforward {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (p q n : ℕ)
    (hp : p + n = 2 * X.complexDimension) (hq : q + n = 2 * Y.complexDimension) :
    X.rationalCohomology p →ₗ[ℚ] Y.rationalCohomology q :=
  (((X.poincareDuality p n hp).hom ≫ singularHomologyPushforward (R := ℚ) (pointsMap f) n) ≫
    (Y.poincareDuality q n hq).inv).hom

theorem poincareDuality_pushforward {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (p q n : ℕ)
    (hp : p + n = 2 * X.complexDimension) (hq : q + n = 2 * Y.complexDimension)
    (a : X.rationalCohomology p) :
    (Y.poincareDuality q n hq).hom (pushforward f p q n hp hq a) =
      singularHomologyPushforward (R := ℚ) (pointsMap f) n ((X.poincareDuality p n hp).hom a) := by
  let z := singularHomologyPushforward (R := ℚ) (pointsMap f) n ((X.poincareDuality p n hp).hom a)
  change (Y.poincareDuality q n hq).hom ((Y.poincareDuality q n hq).inv z) = z
  simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
    ConcreteCategory.congr_hom (Y.poincareDuality q n hq).inv_hom_id z

theorem pushforward_comp {X Y Z : Variety} (f : X.toOver ⟶ Y.toOver) (g : Y.toOver ⟶ Z.toOver)
    (p q r n : ℕ) (hp : p + n = 2 * X.complexDimension) (hq : q + n = 2 * Y.complexDimension)
    (hr : r + n = 2 * Z.complexDimension) :
    (pushforward g q r n hq hr).comp (pushforward f p q n hp hq) =
      pushforward (f ≫ g) p r n hp hr := by
  have hcomp : singularHomologyPushforward (R := ℚ) (pointsMap f) n ≫
      singularHomologyPushforward (R := ℚ) (pointsMap g) n =
      singularHomologyPushforward (R := ℚ) (pointsMap (f ≫ g)) n := by
    have hmap : pointsMap (f ≫ g) = pointsMap f ≫ pointsMap g :=
      Functor.map_comp _ f g
    rw [hmap]
    change simplicialHomologyPushforward (R := ℚ) (TopCat.toSSet.map (pointsMap f)) n ≫
        simplicialHomologyPushforward (R := ℚ) (TopCat.toSSet.map (pointsMap g)) n =
      simplicialHomologyPushforward (R := ℚ) (TopCat.toSSet.map (pointsMap f ≫ pointsMap g)) n
    simp only [Functor.map_comp, simplicialHomologyPushforward, simplicialScalarChainMap,
      SSet.chainComplexMap, HomologicalComplex.homologyMap_comp]
  ext a
  apply (ConcreteCategory.bijective_of_isIso (Z.poincareDuality r n hr).hom).injective
  simp only [LinearMap.comp_apply, poincareDuality_pushforward]
  exact ConcreteCategory.congr_hom hcomp ((X.poincareDuality p n hp).hom a)

/-- The complementary-degree pairing on ordinary Betti cohomology. -/
def pairing (X : Variety) (p n : ℕ) (hp : p + n = 2 * X.complexDimension)
    (a : X.rationalCohomology p) (b : X.rationalCohomology n) : ℚ :=
  Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) (TopCat.of X.analyticSpace) n b
    ((X.poincareDuality p n hp).hom a)

def pairingLinear (X : Variety) (p n : ℕ) (hp : p + n = 2 * X.complexDimension) :
    X.rationalCohomology p →ₗ[ℚ] X.rationalCohomology n →ₗ[ℚ] ℚ :=
  (Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) (TopCat.of X.analyticSpace) n).flip.comp
    (X.poincareDuality p n hp).hom.hom

@[simp] theorem pairingLinear_apply (X : Variety) (p n : ℕ) (hp : p + n = 2 * X.complexDimension)
    (a : X.rationalCohomology p) (b : X.rationalCohomology n) :
    pairingLinear X p n hp a b = pairing X p n hp a b := rfl

/-- The pushforward and pullback are adjoint for the actual Betti pairings. -/
theorem pairing_pushforward {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (p q n : ℕ)
    (hp : p + n = 2 * X.complexDimension) (hq : q + n = 2 * Y.complexDimension)
    (a : X.rationalCohomology p) (b : Y.rationalCohomology n) :
    pairing Y q n hq (pushforward f p q n hp hq a) b =
      pairing X p n hp a (pullback f n b) := by
  unfold pairing
  rw [poincareDuality_pushforward]
  exact (singularEvaluation_naturality (ModuleCat.of ℚ ℚ) (pointsMap f) n b
    ((X.poincareDuality p n hp).hom a)).symm

/-- The rational fundamental class obtained from the canonical integral
orientation class. -/
def rationalFundamental (X : Variety) (n : ℕ) (hn : n = 2 * X.complexDimension) :
    (Evaluation.singularScalarChains (R := ℚ) (TopCat.of X.analyticSpace)).homology n :=
  IntegralHomologyCoefficients.integralToScalarSingularHomology (R := ℚ) (TopCat.of X.analyticSpace) n
    (CompactMeaning.complexFundamentalClassInDegree X.complexDimension (M := X.analyticSpace) n hn)

theorem pairing_eq_evaluate_cup (X : Variety) (p n : ℕ) (hp : p + n = 2 * X.complexDimension)
    (a : X.rationalCohomology p) (b : X.rationalCohomology n) :
    pairing X p n hp a b = Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) (TopCat.of X.analyticSpace)
      (p + n) (OAI.AlgebraicTopology.Products.CupCohomology.singularCohomologyCup
        (R := ℚ) (TopCat.of X.analyticSpace) p n a b) (rationalFundamental X (p + n) hp) := by
  unfold pairing
  rw [X.poincareDuality_apply, MixedCapHomology.mixedSingularCapHomology_apply]
  exact (OAI.AlgebraicTopology.Products.CapCompatibility.singularCohomologyCup_evaluation_cap
    (TopCat.of X.analyticSpace) p n a b (rationalFundamental X (p + n) hp)).symm

private theorem rationalFundamental_degreeCast (X : Variety) {m n : ℕ}
    (hm : m = 2 * X.complexDimension) (hn : n = 2 * X.complexDimension) (h : m = n) :
    (eqToHom (congrArg (fun i =>
      (Evaluation.singularScalarChains (R := ℚ) (TopCat.of X.analyticSpace)).homology i) h))
      (rationalFundamental X m hm) = rationalFundamental X n hn := by
  cases h
  rfl

/-- Graded symmetry of the actual complementary-degree pairing, with
transport of the top-degree fundamental class across the two degree sums. -/
theorem pairing_graded_comm (X : Variety) (p n : ℕ) (hp : p + n = 2 * X.complexDimension)
    (hn : n + p = 2 * X.complexDimension) (a : X.rationalCohomology p) (b : X.rationalCohomology n) :
    pairing X p n hp a b = (-1 : ℚ) ^ (p * n) • pairing X n p hn b a := by
  rw [pairing_eq_evaluate_cup, pairing_eq_evaluate_cup]
  rw [OAI.AlgebraicTopology.Products.CupGradedCommutativity.singularCohomologyCup_graded_comm,
    map_smul, LinearMap.smul_apply, OAI.AlgebraicTopology.Products.CapTranspose.singularEvaluation_cohomologyCast,
    rationalFundamental_degreeCast X hp hn (Nat.add_comm p n)]

theorem pairing_middle_graded_comm (X : Variety) (p : ℕ) (hp : p + p = 2 * X.complexDimension)
    (a b : X.rationalCohomology p) :
    pairing X p p hp a b = (-1 : ℚ) ^ (p * p) • pairing X p p hp b a :=
  pairing_graded_comm X p p hp hp a b

/-- The push-pull identity in every degree from the topological degree on
fundamental classes. This form includes the degree-one identity used for a
birational resolution. -/
theorem pushforward_pullback_of_degree {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (p n : ℕ) (hp : p + n = 2 * X.complexDimension) (hq : p + n = 2 * Y.complexDimension)
    (d : ℚ) (hdeg : singularHomologyPushforward (R := ℚ) (pointsMap f) (p + n)
      (rationalFundamental X (p + n) hp) = d • rationalFundamental Y (p + n) hq)
    (a : Y.rationalCohomology p) :
    pushforward f p p n hp hq (pullback f p a) = d • a := by
  apply (ConcreteCategory.bijective_of_isIso (Y.poincareDuality p n hq).hom).injective
  rw [poincareDuality_pushforward]
  have hsmul : (Y.poincareDuality p n hq).hom (d • a) =
      d • (Y.poincareDuality p n hq).hom a := map_smul (Y.poincareDuality p n hq).hom.hom d a
  rw [hsmul, X.poincareDuality_apply, Y.poincareDuality_apply]
  simp only [MixedCapHomology.mixedSingularCapHomology_apply]
  change singularHomologyPushforward (R := ℚ) (pointsMap f) n
    (OAI.AlgebraicTopology.Products.CapBoundary.singularCapHomology (TopCat.of X.analyticSpace) p n
      (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (pointsMap f) p a)
      (rationalFundamental X (p + n) hp)) = _
  rw [OAI.AlgebraicTopology.Products.CapCompatibility.singularCapHomology_naturality, hdeg]
  exact map_smul _ _ _

#print axioms pushforward_pullback_of_degree
#print axioms pairing_pushforward
#print axioms pairing_graded_comm

end

end Mumford.Betti
