import MumfordUpstream.TopologicalCochainPushforward
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.ModulePushforwardSquare

/-! The analytification pushforward square for modules uses the same
direct-image comparison on the underlying additive sheaves. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open TopologicalCochainPushforward

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000
set_option maxRecDepth 10000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (g : X ⟶ Y)

private abbrev B := AddCommGrpCat.{0}
private abbrev a (Z : Over complexBase) := Analytification.Base.analytificationMap Z
private abbrev b := schemeComplexPointsFunctor.map g
private abbrev f := g.left.base
private abbrev P {S T : TopCat.{0}} (g : S ⟶ T) := TopCat.Sheaf.pushforward B g
private abbrev A (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.analyticHolomorphicStructureSheaf Z
private abbrev F (Z : Over complexBase) := SheafOfModules.toSheaf Z.left.ringCatSheaf
private abbrev Fh (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  SheafOfModules.toSheaf (A Z)
private abbrev π (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.holomorphicModuleDirectImage Z
private abbrev J := ModulePushforwardSquare.analyticHolomorphicModulePushforward g

def additiveAnalytificationPushforwardSquare :
    P (b g) ⋙ P (a Y) ≅ P (a X) ⋙ P (f g) :=
  additivePushforwardComposition (b g) (a Y) ≪≫
    eqToIso (congrArg (fun h => P h) (Analytification.Base.analytificationMap_naturality g)) ≪≫
    (additivePushforwardComposition (a X) (f g)).symm

theorem holomorphicModulePushforwardSquareIso_forget (M : SheafOfModules (A X)) :
    (F Y).map ((ModulePushforwardSquare.holomorphicModulePushforwardSquareIso g).inv.app M) =
      (additiveAnalytificationPushforwardSquare g).hom.app ((Fh X).obj M) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  rfl

#print axioms holomorphicModulePushforwardSquareIso_forget

end
end MumfordUpstream
