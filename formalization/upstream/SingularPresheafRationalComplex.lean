import MumfordUpstream.RelativeRationalComplex
import OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

/-! The rational-to-complex inclusion of ordinary singular cochains
defines a morphism of the actual singular cochain presheaves. -/

namespace MumfordUpstream

open CategoryTheory HomologicalComplex TopologicalSpace Opposite
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev W (X : TopCat.{0}) :=
  (Functor.whiskeringRight (Opens X)ᵒᵖ (ModuleCat.{0} ℂ) (ModuleCat.{0} ℚ)).obj restrictToRational
private abbrev R (X : TopCat.{0}) := (W X).mapHomologicalComplex (.up ℕ)

private def coefficientTerm (X : TopCat.{0}) (n : ℕ) :
    (singularPresheafComplex Q X).X n ⟶ ((R X).obj (singularPresheafComplex C X)).X n where
  app V := (rationalToComplexCochain (TopCat.of V.unop)).f n
  naturality V V' g := by
    let f := (Opens.toTopCat X).map g.unop
    change (Functor.singularPullback Q f).f n ≫ (rationalToComplexCochain ((Opens.toTopCat X).obj V'.unop)).f n =
      (rationalToComplexCochain ((Opens.toTopCat X).obj V.unop)).f n ≫
        restrictToRational.map ((Functor.singularPullback C f).f n)
    simpa only [HomologicalComplex.comp_f,Functor.mapHomologicalComplex_map_f] using
      HomologicalComplex.congr_hom (rationalToComplexCochain_pullback f) n

/-- The map concerns genuine singular cochains on every open and
respects their cochain differential. -/
def rationalToComplexSingularPresheafMap (X : TopCat.{0}) :
    singularPresheafComplex Q X ⟶ (R X).obj (singularPresheafComplex C X) where
  f n := coefficientTerm X n
  comm' i j _ := by
    apply NatTrans.ext
    funext V
    exact (rationalToComplexCochain (TopCat.of V.unop)).comm i j

theorem rationalToComplexSingularPresheafMap_f_app (X : TopCat.{0}) (n : ℕ) (V : Opens X) :
    ((rationalToComplexSingularPresheafMap X).f n).app (op V) =
      (rationalToComplexCochain (TopCat.of V)).f n := rfl

#print axioms rationalToComplexSingularPresheafMap

end
end MumfordUpstream
