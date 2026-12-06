import MumfordUpstream.AnalyticCartierComplement
import MumfordUpstream.SheafStalkwiseSubcomplex

/-! Cochain construction for the actual analytified Cartier log terms,
using the native differential on the complement once its stalks preserve
these terms. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open MumfordUpstream.SheafStalkwiseSubcomplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

private abbrev B := AddCommGrpCat.{0}
private abbrev T (Z : Over complexBase) : TopCat.{0} :=
  ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor.obj Z

variable {U Y : Over complexBase} (j : U ⟶ Y) [IsOpenImmersion j.left]
  [IsIntegral U.left] [Smooth U.hom] [IsIntegral Y.left] [Smooth Y.hom]

private abbrev jAn : T U ⟶ T Y := ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor.map j
private abbrev P := TopCat.Sheaf.pushforward B (jAn j)
private abbrev F (Z : Over complexBase) := sheafCompose (Opens.grothendieckTopology (T Z))
  (forget₂ (ModuleCat.{0} ℂ) B)

local instance additiveComplexForget (Z : Over complexBase) : (F Z).Additive := ⟨by intros; rfl⟩
local instance additiveOpenPushforward : (P j).Additive := ⟨by intros; rfl⟩

/-- Native holomorphic de Rham cochains on the complement, pushed
forward to the actual ambient topological space. -/
def analyticOpenHolomorphicCochains : CochainComplex ((T Y).Sheaf B) ℕ := by
  let : (F U ⋙ P j).PreservesZeroMorphisms := ⟨by intros; rfl⟩
  exact ((F U ⋙ P j).mapHomologicalComplex (.up ℕ)).obj
    (Algebraic.HolomorphicSheafMap.analyticHolomorphicSheafComplex U)

variable {D : Scheme.{0}} (i : D ⟶ Y.left)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (h : ∀ x : D, i x ∉ j.left.opensRange)

/-- The additive sheaf underlying each actual analytified log module. -/
abbrev analyticCartierLogAdditiveTerm (q : ℕ) : (T Y).Sheaf B :=
  (SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)).obj
    ((StructureMorphism.algebraicModuleHolomorphicAnalytification Y).obj (cartierLogModule Y i q hI))

/-- Actual logarithmic terms map to the ordinary holomorphic complex on the
complement. This is the additive arrow obtained from the ringed-space map. -/
def analyticCartierLogOrdinaryTermMap (q : ℕ) :
    analyticCartierLogAdditiveTerm i hI q ⟶ (analyticOpenHolomorphicCochains j).X q := by
  let k := (SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)).map
    (analyticCartierLogComplementMap j i q hI h)
  let e := ModuleForget.holomorphicModuleSheafForgetIso (RegularSmoothness.NativeModel U)
    (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints U) q
  let p : analyticCartierLogAdditiveTerm i hI q ⟶
      (P j).obj ((SheafOfModules.toSheaf.{0}
        (StructureMorphism.analyticHolomorphicStructureSheaf U)).obj
        (AnalytifiedForm.analyticHolomorphicFormModuleSheaf U q)) := k
  exact p ≫ (P j).map e.hom

private abbrev stalk (x : T Y) := TopCat.Sheaf.forget B (T Y) ⋙ TopCat.Presheaf.stalkFunctor B x

variable [∀ q, Mono (analyticCartierLogOrdinaryTermMap j i hI h q)]
  (hd : ∀ (q : ℕ) (x : T Y) (a : (stalk x).obj (analyticCartierLogAdditiveTerm i hI q)),
    ∃ b : (stalk x).obj (analyticCartierLogAdditiveTerm i hI (q+1)),
      (stalk x).map (analyticCartierLogOrdinaryTermMap j i hI h (q+1)) b =
        (stalk x).map (analyticCartierLogOrdinaryTermMap j i hI h q ≫
          (analyticOpenHolomorphicCochains j).d q (q+1)) a)

/-- The analytic logarithmic complex with actual Cartier terms, induced
by the ordinary exterior differential which preserves them on stalks. -/
def analyticCartierLogCochain : CochainComplex ((T Y).Sheaf B) ℕ :=
  restrictedCochainComplex (analyticOpenHolomorphicCochains j)
    (analyticCartierLogAdditiveTerm i hI) (analyticCartierLogOrdinaryTermMap j i hI h) hd

/-- Literal realization into ordinary holomorphic de Rham cochains. -/
def analyticCartierLogCochainInclusion :
    analyticCartierLogCochain j i hI h hd ⟶ analyticOpenHolomorphicCochains j :=
  restrictedCochainComplexInclusion (analyticOpenHolomorphicCochains j)
    (analyticCartierLogAdditiveTerm i hI) (analyticCartierLogOrdinaryTermMap j i hI h) hd

#print axioms analyticCartierLogOrdinaryTermMap
#print axioms analyticCartierLogCochainInclusion

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
