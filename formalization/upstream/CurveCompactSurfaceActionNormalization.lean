import MumfordUpstream.CurveSurfaceActionAbsolute
import MumfordUpstream.CurveFiniteSurfaceCoverSum
import MumfordUpstream.RationalOrdinaryBettiPullback

/-! Ordinary Betti action formulas give the same compact correction
classes in the Leray calculation. -/

namespace MumfordUpstream.CurveCompactSurfaceActionNormalization

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveLerayShift
open Mumford.DerivedOpenSupport Mumford.CurveFiberStalk
open MumfordUpstream.CurveSurfaceDerivedBettiClasses MumfordUpstream.CurveFiniteSurfaceLeray
open MumfordUpstream.CurveSurfaceActionAbsolute MumfordUpstream.RationalOrdinaryBettiPullback
open MumfordUpstream.RationalDirectImageOpenBaseChange
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev Q := ModuleCat.of ℚ ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _

variable {X B : TopCat.{0}} {V : Opens B} (f : X ⟶ B) (C : CompactSurfaceCover V)

private abbrev U := (Opens.map f).obj V
private abbrev X₀ := (Opens.toTopCat X).obj (U f (V := V))
private abbrev f₀ := restrictedMap f V
private abbrev S := (Opens.toTopCat B).obj V
private abbrev pull {A B : TopCat.{0}} (k : A ⟶ B) (n : ℕ) :=
  Functor.singularCohomologyPullback Q k n

variable [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace (X₀ f (V := V))] [StronglyLocallyContractibleSpace (X₀ f (V := V))]
  [MetrizableSpace (X₀ f (V := V))]
  [LocallyPathConnectedSpace C.openCurve] [StronglyLocallyContractibleSpace C.openCurve]
  [MetrizableSpace C.openCurve]
  [LocallyPathConnectedSpace C.compactCurve] [StronglyLocallyContractibleSpace C.compactCurve]
  [MetrizableSpace C.compactCurve]
  (JT : InjectiveResolution (constantRationalSheaf C.openCurve))
  (JX : InjectiveResolution (constantRationalSheaf (X₀ f (V := V))))
  (JC : InjectiveResolution (constantRationalSheaf C.compactCurve))
  (J : InjectiveResolution (constantRationalSheaf X))

private abbrev cS := singularCohomologyPresheafTopIso Q C.openCurve 1
private abbrev cT := singularCohomologyPresheafTopIso Q (X₀ f (V := V)) 5
private abbrev Sc := totalBettiSheafIso C.νbar JC 1
private abbrev SX := totalBettiSheafIso f J 5
private abbrev s := totalBettiSheafIso (f₀ f (V := V)) JX 5

/-- A cohomological Betti equality on the common open computes the exact
compact correction used in the Leray proof. -/
theorem compactSurfaceCoverAction_eq_of_Betti
    (u : (directImageConstant C.ν)⟦(-4 : ℤ)⟧ ⟶ directImageConstant (f₀ f (V := V)))
    (a : Basic.singularCohomology Q C.compactCurve 1) (b : Basic.singularCohomology Q X 5)
    (hBetti : ((surfaceSourceBettiIso C.ν JT).hom ≫ (rationalHypercohomology (S (V := V)) 5).map u ≫
        (surfaceTargetBettiIso (f₀ f (V := V)) JX).hom)
        ((cS C).inv (pull C.i 1 a)) = (cT f (V := V)).inv (pull (U f (V := V)).inclusion' 5 b)) :
    compactSurfaceCoverAction f C u ((Sc C JC).hom a) =
      restrictCohomology (U f (V := V)).inclusion' (U f (V := V)).isOpenEmbedding 5 ((SX f J).hom b) := by
  have h₁ := ConcreteCategory.congr_hom (totalBettiSheafIso_pullback C.i JT JC C.νbar C.ν C.openEmbedding 1) a
  have h₂ := ConcreteCategory.congr_hom
    (totalBettiSheafIso_pullback (U f (V := V)).inclusion' JX J f (f₀ f (V := V)) (U f (V := V)).isOpenEmbedding 5) b
  have hA := ConcreteCategory.congr_hom (surfaceAction_absolute C.ν (f₀ f (V := V)) JT JX u) (pull C.i 1 a)
  let γ := (cT f (V := V))
  let β := (cS C)
  let M := (surfaceSourceBettiIso C.ν JT).hom ≫ (rationalHypercohomology (S (V := V)) 5).map u ≫
    (surfaceTargetBettiIso (f₀ f (V := V)) JX).hom
  let A := (hypercohomology_pushforwardIso C.ν 1 (constantRationalComplex C.openCurve)).inv ≫
    shiftedCohomologyMap 4 1 u ≫
    (hypercohomology_pushforwardIso (f₀ f (V := V)) 5 (constantRationalComplex (X₀ f (V := V)))).hom
  change restrictCohomology C.i C.openEmbedding 1 ((Sc C JC).hom a) =
    (totalBettiSheafIso C.ν JT 1).hom (pull C.i 1 a) at h₁
  change restrictCohomology (U f (V := V)).inclusion' (U f (V := V)).isOpenEmbedding 5 ((SX f J).hom b) =
    (s f JX (V := V)).hom (pull (U f (V := V)).inclusion' 5 b) at h₂
  change A ((totalBettiSheafIso C.ν JT 1).hom (pull C.i 1 a)) =
    (s f JX (V := V)).hom (γ.hom (M (β.inv (pull C.i 1 a)))) at hA
  change A (restrictCohomology C.i C.openEmbedding 1 ((Sc C JC).hom a)) = _
  rw [h₁,h₂,hA,hBetti]
  exact congrArg (s f JX (V := V)).hom (ConcreteCategory.congr_hom γ.inv_hom_id _)

#print axioms compactSurfaceCoverAction_eq_of_Betti

end
end MumfordUpstream.CurveCompactSurfaceActionNormalization
