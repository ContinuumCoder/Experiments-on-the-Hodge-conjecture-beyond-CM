import MumfordUpstream.BettiPushforward
import OAI.AlgebraicGeometry.Cycles.Functoriality.UnitCap

/-! Composition and properness for the Betti maps of projective varieties. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Mumford.Betti

open CategoryTheory AlgebraicGeometry
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Cohomology.Singular.EvaluationNaturality

/-- Evaluation of the contravariant composition law for native pullback. -/
theorem pullback_comp_eval {X Y Z : Variety} (f : X.toOver ⟶ Y.toOver) (g : Y.toOver ⟶ Z.toOver)
    (n : ℕ) (z : Z.rationalCohomology n) : pullback f n (pullback g n z) = pullback (f ≫ g) n z := by
  let F := OAI.AlgebraicGeometry.Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) n
  exact (ConcreteCategory.congr_hom (F.map_comp g.op f.op) z).symm

/-- Evaluation of the composition law for native proper pushforward. -/
theorem pushforward_comp_eval {X Y Z : Variety} (f : X.toOver ⟶ Y.toOver) (g : Y.toOver ⟶ Z.toOver)
    (p q r n : ℕ) (hp : p + n = 2 * X.complexDimension) (hq : q + n = 2 * Y.complexDimension)
    (hr : r + n = 2 * Z.complexDimension) (a : X.rationalCohomology p) :
    pushforward g q r n hq hr (pushforward f p q n hp hq a) = pushforward (f ≫ g) p r n hp hr a :=
  DFunLike.congr_fun (pushforward_comp f g p q r n hp hq hr) a

/-- Poincaré pushforward along the identity is the identity on classes. -/
theorem pushforward_id (X : Variety) (p n : ℕ) (h : p + n = 2 * X.complexDimension)
    (a : X.rationalCohomology p) : pushforward (𝟙 X.toOver) p p n h h a = a := by
  apply (ConcreteCategory.bijective_of_isIso (X.poincareDuality p n h).hom).injective
  rw [poincareDuality_pushforward]
  have hh : pointsMap (𝟙 X.toOver) = 𝟙 (TopCat.of X.analyticSpace) := CategoryTheory.Functor.map_id _ _
  rw [hh]
  change simplicialHomologyPushforward (R := ℚ) (TopCat.toSSet.map
    (𝟙 (TopCat.of X.analyticSpace))) n ((X.poincareDuality p n h).hom a) = _
  simp only [CategoryTheory.Functor.map_id, simplicialHomologyPushforward, simplicialScalarChainMap,
    SSet.chainComplexMap, HomologicalComplex.homologyMap_id]
  rfl

/-- Maps over the complex base between these projective varieties are proper. -/
theorem projectiveMap_isProper {X Y : Variety} (f : X.toOver ⟶ Y.toOver) : IsProper f.left := by
  have hp : IsProper (f.left ≫ Y.structureMap) := by
    rw [show f.left ≫ Y.structureMap = X.structureMap from f.w]
    exact X.presentation.isProper
  exact @IsProper.of_comp _ _ _ f.left Y.structureMap hp Y.presentation.isProper.toIsSeparated

end Mumford.Betti

namespace Mumford.GeometricCorrespondences

open CategoryTheory OAI.AlgebraicGeometry
open Mumford.Betti

/-- The even cycle-class pushforward agrees with the native Poincaré
pushforward whenever the indicated complementary degree exists. -/
theorem evenPushforward_eq_native {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hf : AlgebraicGeometry.IsProper f.left) (p q n : ℕ)
    (hdeg : p + Y.complexDimension = q + X.complexDimension)
    (hX : (p + p) + n = 2 * X.complexDimension) (hY : (q + q) + n = 2 * Y.complexDimension) :
    Cycles.Functoriality.UnitCap.cohomologyPushforward f hf p q hdeg =
      Mumford.Betti.pushforward f (p + p) (q + q) n hX hY := by
  have hbound : p ≤ X.complexDimension := by omega
  have hn : n = 2 * (X.complexDimension - p) := by omega
  subst n
  rw [Cycles.Functoriality.UnitCap.cohomologyPushforward_eq_poincare _ _ _ _ _ hbound]
  simp only [Mumford.Betti.pushforward, Mumford.Betti.pointsMap, Category.assoc]

end Mumford.GeometricCorrespondences

end
