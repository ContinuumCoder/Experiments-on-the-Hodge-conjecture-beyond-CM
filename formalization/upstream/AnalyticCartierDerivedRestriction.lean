import MumfordUpstream.AnalyticCartierDerivedOpen
import MumfordUpstream.AnalyticCartierOrdinaryInclusion
import MumfordUpstream.PositiveDerivedImageNaturality

/-! The ordinary-to-log arrow compares with the actual holomorphic
restriction and the derived direct image on the complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open MumfordUpstream.PositiveCochainDerivedDirectImage

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev B := AddCommGrpCat.{0}
private abbrev T (Z : Over complexBase) := schemeComplexPointsFunctor.obj Z
private abbrev A (Z : Over complexBase) := (T Z).Sheaf B
local instance chartDerived (Z : Over complexBase) : HasDerivedCategory (A Z) :=
  HasDerivedCategory.standard _

variable {U Y : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (j : U ⟶ Y) [IsOpenImmersion j.left]

private abbrev P := TopCat.Sheaf.pushforward B (schemeComplexPointsFunctor.map j)
local instance chartPushAdditive : (P j).Additive := ⟨by intros; rfl⟩
private abbrev Q := DerivedCategory.Plus.Q (C := A Y)
private abbrev O := analyticOrdinaryHolomorphicCochains

/-- The derived realization of actual holomorphic restriction on the
native analytic complement. -/
def analyticOrdinaryToDerivedComplement :=
  positiveCochainToRightDerivedPushforward (P j) (O Y) (O U) (analyticOrdinaryHolomorphicRestriction j) ≫
    (P j).rightDerivedFunctorPlus.map (ordinaryHolomorphicComplexConstantIso U).hom

variable {D : Scheme.{0}} (i : D ⟶ Y.left)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (h : ∀ x : D, i x ∉ j.left.opensRange)

private abbrev L := analyticCartierLogAdditiveTerm i hI
private abbrev m := analyticCartierLogOrdinaryTermMap j i hI h
private abbrev stalk (x : T Y) := TopCat.Sheaf.forget B (T Y) ⋙ TopCat.Presheaf.stalkFunctor B x

variable [∀ n, Mono (m j i hI h n)]
  (hd : ∀ (n : ℕ) (x : T Y) (a : (stalk x).obj (L i hI n)),
    ∃ b : (stalk x).obj (L i hI (n+1)),
      (stalk x).map (m j i hI h (n+1)) b =
        (stalk x).map (m j i hI h n ≫ (analyticOpenHolomorphicCochains j).d n (n+1)) a)

theorem analyticCartierDerivedRestriction_comp :
    Q.map (positiveComplexMap (analyticCartierOrdinaryInclusion j i hI h hd)) ≫
      analyticCartierLogToDerivedComplement j i hI h hd = analyticOrdinaryToDerivedComplement j := by
  let a := analyticCartierOrdinaryInclusion j i hI h hd
  let b := analyticCartierLogCochainInclusion j i hI h hd
  let t := (P j).rightDerivedFunctorPlus.map (ordinaryHolomorphicComplexConstantIso U).hom
  let K := analyticCartierLogCochain j i hI h hd
  let Z := positiveCochainToRightDerivedPushforward (P j)
  have h₁ : Q.map (positiveComplexMap a) ≫ Z K (O U) b =
      Z (O Y) (O U) (a ≫ b) :=
    positiveCochainToRightDerivedPushforward_precomp (P j) (K := O Y) (K' := K) (L := O U) a b
  have h₂ : a ≫ b = analyticOrdinaryHolomorphicRestriction j :=
    analyticCartierOrdinaryInclusion_realization j i hI h hd
  change Q.map (positiveComplexMap a) ≫ Z K (O U) b ≫ t =
    Z (O Y) (O U) (analyticOrdinaryHolomorphicRestriction j) ≫ t
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ t) (h₁.trans (congrArg (Z (O Y) (O U)) h₂)))

#print axioms analyticCartierDerivedRestriction_comp

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
