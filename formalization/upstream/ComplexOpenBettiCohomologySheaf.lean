import MumfordUpstream.ComplexOpenSingularBetti
import OAI.AlgebraicTopology.Cohomology.Singular.Stalk
import OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

/-! The open Betti cohomology presheaf computes the cohomology sheaf of
the pushed-forward complex singular resolution. The comparison on an
ambient open uses the singular cochains of its actual inverse image. -/

namespace MumfordUpstream.ComplexOpenBettiCohomologySheaf

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev Coeff := ModuleCat.{0} ℂ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev S (X : TopCat.{0}) := X.Sheaf Coeff
private abbrev F {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Coeff f
private abbrev K (X : TopCat.{0}) := SheafResolution.singularSheafComplex X

local instance (X : TopCat.{0}) : HasSheafify (J X) Coeff := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (F f).Additive := ⟨by intros; rfl⟩

abbrev openBettiCohomologyPresheaf {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :=
  (TopCat.Presheaf.pushforward Coeff f).obj (singularCohomologyPresheaf C X n)

abbrev openSingularComplex {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  ((F f).mapHomologicalComplex (.up ℕ)).obj (K X)

private abbrev openRaw {X : TopCat.{0}} (U : Opens X) :=
  OpenSheafComparison.singularCochainsToOpenSheafSections C X U

private theorem openRaw_isIso {X : TopCat.{0}} [MetrizableSpace X] (U : Opens X) (n : ℕ) :
    IsIso (homologyMap (openRaw U) n) := by
  let : MetricSpace X := metrizableSpaceMetric X
  let : QuasiIso (openRaw U) :=
    OpenSheafComparison.quasiIso_singularCochainsToOpenSheafSections_of_paracompact ℂ X U
  infer_instance

/-- The comparison on sections identifies the ordinary Betti cohomology
of each open inverse image with the section cohomology of the complex. -/
def openBettiCohomologyPresheafIso {X Y : TopCat.{0}} [MetrizableSpace X]
    (f : X ⟶ Y) (n : ℕ) :
    openBettiCohomologyPresheaf f n ≅
      SheafSections.sheafSectionCohomologyPresheaf (openSingularComplex f) n := by
  let P (V : Opens Y) := (Opens.map f).obj V
  refine NatIso.ofComponents (fun V =>
    @asIso _ _ _ _ (homologyMap (openRaw (P V.unop)) n) (openRaw_isIso (P V.unop) n)) ?_
  intro V W g
  let a := (Opens.map f).map g.unop
  have h := congrArg (fun t => homologyMap t n)
    (OpenSheafComparison.singularCochainsToOpenSheafSections_naturality C X a)
  rw [homologyMap_comp,homologyMap_comp] at h
  exact h

private def sheafifySectionCohomology {X : TopCat.{0}}
    (L : CochainComplex (S X) ℕ) (n : ℕ) :
    (presheafToSheaf (J X) Coeff).obj (SheafSections.sheafSectionCohomologyPresheaf L n) ≅
      L.homology n := by
  let G := presheafToSheaf (J X) Coeff
  let : PreservesFiniteLimits G := inferInstanceAs (PreservesFiniteLimits (presheafToSheaf (J X) Coeff))
  let : PreservesFiniteColimits G := inferInstanceAs (PreservesFiniteColimits (presheafToSheaf (J X) Coeff))
  let : G.Additive := Functor.additive_of_preserves_binary_products G
  let : (sheafToPresheaf (J X) Coeff).Additive := Functor.additive_of_preserves_binary_products _
  let L₀ := SheafSections.sheafUnderlyingCochainComplex L
  let e := @asIso _ _ _ _ (sheafificationAdjunction (J X) Coeff).counit
    (sheafification_reflective (J := J X) (D := Coeff))
  let H := HomologicalComplex.homologyFunctor (S X) (.up ℕ) n
  exact G.mapIso (Stalk.openCohomologyPresheafIso L₀ n) ≪≫ ((L₀.sc n).mapHomologyIso G).symm ≪≫
    H.mapIso ((NatIso.mapHomologicalComplex e (.up ℕ)).app L)

/-- The sheafification of ordinary Betti groups on the inverse images
computes the cohomology sheaf of the positive singular complex. -/
def openBettiCohomologySheafIso {X Y : TopCat.{0}} [MetrizableSpace X] (f : X ⟶ Y) (n : ℕ) :
    (presheafToSheaf (J Y) Coeff).obj (openBettiCohomologyPresheaf f n) ≅
      (openSingularComplex f).homology n :=
  (presheafToSheaf (J Y) Coeff).mapIso (openBettiCohomologyPresheafIso f n) ≪≫
    sheafifySectionCohomology (openSingularComplex f) n

#print axioms openBettiCohomologyPresheafIso
#print axioms openBettiCohomologySheafIso

end
end MumfordUpstream.ComplexOpenBettiCohomologySheaf
