import MumfordUpstream.AnalyticUnitBoundaryRemoval
import MumfordUpstream.AnalyticResidueTermBoundaryRemoval
import MumfordUpstream.PositiveCochainDerivedDirectImage

/-! Equal complex structure morphisms give the same closed ordinary
analytic de Rham complex in the fixed ambient category. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev B := AddCommGrpCat.{0}
private abbrev T (X : Over complexBase) := schemeComplexPointsFunctor.obj X
private abbrev P {X Y : Over complexBase} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B (schemeComplexPointsFunctor.map f)
local instance closedScalarUnderlyingZero {X Y : Over complexBase} (f : X ⟶ Y) :
    (P f).PreservesZeroMorphisms := ⟨by intros; rfl⟩
local instance closedScalarOverIntegral {X : Scheme.{0}} [IsIntegral X] (a : X ⟶ complexBase) :
    IsIntegral (Over.mk a).left := inferInstanceAs (IsIntegral X)
local instance closedScalarOverSmooth {X : Scheme.{0}} (a : X ⟶ complexBase) [Smooth a] :
    Smooth (Over.mk a).hom := inferInstanceAs (Smooth a)

def analyticClosedOrdinaryComplex {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
    (f : X ⟶ Y) : CochainComplex ((T Y).Sheaf B) ℕ :=
  ((P f).mapHomologicalComplex (.up ℕ)).obj (analyticOrdinaryHolomorphicCochains X)

def closedMapFromComposedStructure (Y : Over complexBase) {X : Scheme.{0}} (f : X ⟶ Y.left) :
    Over.mk (f ≫ Y.hom) ⟶ Y :=
  Over.homMk f rfl

theorem closedMapFromComposedStructure_left (Y : Over complexBase) {X : Scheme.{0}} (f : X ⟶ Y.left) :
    (closedMapFromComposedStructure Y f).left = f := rfl

theorem closedMapFromComposedStructure_isClosed (Y : Over complexBase) {X : Scheme.{0}}
    (f : X ⟶ Y.left) [IsClosedImmersion f] :
    IsClosedImmersion (closedMapFromComposedStructure Y f).left :=
  inferInstanceAs (IsClosedImmersion f)

theorem analyticClosedOrdinaryComplex_structureChange {X : Scheme.{0}} [IsIntegral X] {Y : Over complexBase}
    {a b : X ⟶ complexBase} (e : a = b) [Smooth a] [Smooth b]
    (f : Over.mk a ⟶ Y) (g : Over.mk b ⟶ Y) (h : f.left = g.left) :
    analyticClosedOrdinaryComplex f = analyticClosedOrdinaryComplex g := by
  subst b
  rw [show f = g from Over.OverMorphism.ext h]

def analyticClosedOrdinaryStructureIso {X : Scheme.{0}} [IsIntegral X] {Y : Over complexBase}
    {a b : X ⟶ complexBase} (e : a = b) [Smooth a] [Smooth b]
    (f : Over.mk a ⟶ Y) (g : Over.mk b ⟶ Y) (h : f.left = g.left) :
    analyticClosedOrdinaryComplex f ≅ analyticClosedOrdinaryComplex g :=
  eqToIso (analyticClosedOrdinaryComplex_structureChange e f g h)

theorem analyticClosedOrdinaryStructureIso_f {X : Scheme.{0}} [IsIntegral X] {Y : Over complexBase}
    {a b : X ⟶ complexBase} (e : a = b) [Smooth a] [Smooth b]
    (f : Over.mk a ⟶ Y) (g : Over.mk b ⟶ Y) (h : f.left = g.left) (q : ℕ) :
    (analyticClosedOrdinaryStructureIso e f g h).hom.f q =
      eqToHom (congrArg (fun L : CochainComplex ((T Y).Sheaf B) ℕ => L.X q)
        (analyticClosedOrdinaryComplex_structureChange e f g h)) := by
  subst b
  have h' : f = g := Over.OverMorphism.ext h
  subst g
  rfl

local instance composedStructureSmooth {D Y : Over complexBase} (f : D ⟶ Y) [Smooth D.hom] :
    Smooth (f.left ≫ Y.hom) :=
  (Over.w f).symm ▸ (inferInstance : Smooth D.hom)

def analyticClosedOrdinaryCanonicalTransport {D Y : Over complexBase} [IsIntegral D.left] [Smooth D.hom]
    (f : D ⟶ Y) :
    analyticClosedOrdinaryComplex (closedMapFromComposedStructure Y f.left) ≅ analyticClosedOrdinaryComplex f := by
  let f' : Over.mk D.hom ⟶ Y := f
  exact analyticClosedOrdinaryStructureIso (Over.w f) (closedMapFromComposedStructure Y f.left) f'
    (closedMapFromComposedStructure_left Y f.left)

def analyticResidueOrdinaryCoefficientTransport {D Y : Over complexBase} [IsIntegral D.left] [Smooth D.hom]
    (f : D ⟶ Y) (q : ℕ) :
    (P (analyticResidueDivisorInclusion f.left)).obj
      ((analyticOrdinaryHolomorphicCochains (analyticResidueDivisorOver f.left)).X q) ≅
    (analyticClosedOrdinaryComplex f).X q :=
  (HomologicalComplex.eval _ (.up ℕ) q).mapIso (analyticClosedOrdinaryCanonicalTransport f)

#print axioms analyticClosedOrdinaryComplex_structureChange
#print axioms analyticClosedOrdinaryStructureIso_f
#print axioms analyticClosedOrdinaryCanonicalTransport
#print axioms analyticResidueOrdinaryCoefficientTransport

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

