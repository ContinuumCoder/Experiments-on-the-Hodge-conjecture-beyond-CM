import MumfordUpstream.AlgebraicTruncationDerivedOpen

/-! Coefficient restriction of a retained algebraic truncation is the
restriction of the actual ordinary form on the same Zariski open. -/

namespace MumfordUpstream.AlgebraicTruncationDerivedOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.AlgebraicTruncationAnalyticClass
open MumfordUpstream.ComplexDerivedGlobalRestriction MumfordUpstream.DerivedRestrictionAdjunction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable {X Y : Over complexBase} (j : X ⟶ Y) [IsOpenImmersion j.left]
  [IsIntegral X.left] [IsIntegral Y.left] [Smooth X.hom] [Smooth Y.hom]
  [MetrizableSpace (schemeComplexPoints X)] [MetrizableSpace (schemeComplexPoints Y)]

theorem algebraicTruncationOpenDirectMap_underlying (r : ℕ) :
    (algebraicTruncationOpenDirectMap j r).hom ≫
      ((Algebraic.Sheaves.directImage j).mapHomologicalComplex (.up ℤ)).map
        (algebraicTruncationInclusionInt X r) =
    algebraicTruncationInclusionInt Y r ≫ OpenForms.deRhamSheafDirectImageInt j := by
  let G := Algebraic.Sheaves.inverseImage j
  let F := Algebraic.Sheaves.directImage j
  let adj := TopologicalSheafPullback.sheafImageAdjunction j.left.base
  let a := algebraicTruncationInclusionInt Y r
  let b := OpenForms.deRhamSheafPullbackInt j
  let c := algebraicTruncationInclusionInt X r
  let u := Algebraic.TruncatedPullback.algebraicTruncatedPullbackInt j r
  let A := OpenForms.imageComplexAdjunctionInt j
  let t := OpenForms.deRhamSheafDirectImageInt j
  have hNorm : A.homEquiv _ _ b = t := (A.homEquiv _ _).apply_symm_apply t
  have hTerm (n : ℤ) :
      adj.unit.app ((Algebraic.Sheaves.algebraicDeRhamSheafComplexInt Y).X n) ≫
        F.map (b.f n) = t.f n :=
    congrArg (fun g => g.f n) ((A.homEquiv_unit _ _ b).symm.trans hNorm)
  have h₀ : u ≫ c = ((G).mapHomologicalComplex (.up ℤ)).map a ≫ b :=
    Algebraic.TruncatedPullback.algebraicTruncatedPullbackInt_inclusion j r
  apply HomologicalComplex.Hom.ext
  funext n
  have h₁ : u.f n ≫ c.f n = G.map (a.f n) ≫ b.f n := congrArg (fun g => g.f n) h₀
  have hu : a.f n ≫ adj.unit.app ((Algebraic.Sheaves.algebraicDeRhamSheafComplexInt Y).X n) =
      adj.unit.app ((algebraicTruncationPlus Y r).obj.X n) ≫ F.map (G.map (a.f n)) :=
    adj.unit.naturality (a.f n)
  change (adj.unit.app ((algebraicTruncationPlus Y r).obj.X n) ≫ F.map (u.f n)) ≫ F.map (c.f n) =
    a.f n ≫ t.f n
  rw [Category.assoc,← F.map_comp,h₁,F.map_comp,← Category.assoc,← hu,Category.assoc,hTerm]

#print axioms algebraicTruncationOpenDirectMap_underlying

end
end MumfordUpstream.AlgebraicTruncationDerivedOpen
