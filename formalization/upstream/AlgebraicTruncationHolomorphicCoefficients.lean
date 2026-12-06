import MumfordUpstream.AlgebraicTruncationHolomorphicDirect

/-! The holomorphic direct image of a truncated algebraic form is the
ordinary direct image of the same included form. -/

namespace MumfordUpstream.AlgebraicTruncationAnalyticClass

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexDerivedGlobalRestriction MumfordUpstream.DerivedRestrictionAdjunction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev C := ModuleCat.{0} ℂ
private abbrev Sh := ConstantSheafSections.ComplexSheaves
private abbrev Y (X : Over complexBase) := TopCat.of X.left
private abbrev T := OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace
private abbrev f (X : Over complexBase) : T X ⟶ Y X := Analytification.Base.analytificationMap X
private abbrev L (X : Over complexBase) := Analytic.De.analytificationInverseImage X

local instance truncationCoefficientAdd (X : Over complexBase) : (L X).Additive :=
  Analytic.De.analytificationInverseImageAdditive X
local instance truncationCoefficientLim (X : Over complexBase) : PreservesFiniteLimits (L X) :=
  Analytic.De.analytificationInverseImagePreservesFiniteLimits X
local instance truncationCoefficientColim (X : Over complexBase) : PreservesFiniteColimits (L X) :=
  Analytic.De.analytificationInverseImagePreservesFiniteColimits X

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]

theorem algebraicTruncationHolomorphicDirectMap_underlying (r : ℕ) :
    (algebraicTruncationHolomorphicDirectMap X r).hom =
      algebraicTruncationInclusionInt X r ≫ Holomorphic.Int.algebraicToHolomorphicDirectImageInt X := by
  let G := L X
  let F := direct (f X)
  let adj := Analytic.De.analytificationAdjunction X
  let a := algebraicTruncationInclusionInt X r
  let b := Holomorphic.Int.algebraicToHolomorphicSheafMapInt X
  let A := Analytic.De.analytificationComplexAdjunctionInt X
  have hb : A.homEquiv _ _ b = Holomorphic.Int.algebraicToHolomorphicDirectImageInt X :=
    Holomorphic.Int.algebraicToHolomorphicSheafMapInt_normalization X
  have ha (n : ℤ) :
      (adj.unit.app ((Algebraic.Sheaves.algebraicDeRhamSheafComplexInt X).X n)) ≫
        F.map (b.f n) = (Holomorphic.Int.algebraicToHolomorphicDirectImageInt X).f n := by
    have h₀ := congrArg (fun g => g.f n) ((A.homEquiv_unit _ _ b).symm.trans hb)
    exact h₀
  apply HomologicalComplex.Hom.ext
  funext n
  change adj.unit.app ((algebraicTruncationPlus X r).obj.X n) ≫ F.map (G.map (a.f n) ≫ b.f n) =
    a.f n ≫ (Holomorphic.Int.algebraicToHolomorphicDirectImageInt X).f n
  have hu : a.f n ≫ adj.unit.app ((Algebraic.Sheaves.algebraicDeRhamSheafComplexInt X).X n) =
      adj.unit.app ((algebraicTruncationPlus X r).obj.X n) ≫ F.map (G.map (a.f n)) :=
    adj.unit.naturality (a.f n)
  rw [F.map_comp, ← Category.assoc, ← hu, Category.assoc, ha]

#print axioms algebraicTruncationHolomorphicDirectMap_underlying

end
end MumfordUpstream.AlgebraicTruncationAnalyticClass
