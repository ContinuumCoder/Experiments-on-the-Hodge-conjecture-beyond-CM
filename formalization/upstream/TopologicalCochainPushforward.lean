import MumfordUpstream.ComplexSheafUnderlyingHypercohomology
import MumfordUpstream.NativeHolomorphicSheafPullback

/-! Direct images compose before taking cohomology, and their
ordinary additive cochain models forget scalars term by term. -/

namespace MumfordUpstream.TopologicalCochainPushforward

open CategoryTheory TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev C := ModuleCat.{0} ℂ
private abbrev A := AddCommGrpCat.{0}
private abbrev P (B : Type*) [Category B] {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f
private abbrev U (X : TopCat.{0}) := sheafCompose (Opens.grothendieckTopology X) (forget₂ C A)

local instance pushZeroModule {X Y : TopCat.{0}} (f : X ⟶ Y) : (P C f).PreservesZeroMorphisms :=
  ⟨by intros; rfl⟩
local instance pushZeroAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (P A f).PreservesZeroMorphisms :=
  ⟨by intros; rfl⟩
local instance underlyingZero (X : TopCat.{0}) : (U X).PreservesZeroMorphisms :=
  ⟨by intros; rfl⟩

def modulePushforwardComposition {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P C f ⋙ P C g ≅ P C (f ≫ g) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

def additivePushforwardComposition {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P A f ⋙ P A g ≅ P A (f ≫ g) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

def underlyingPushforward {X Y : TopCat.{0}} (f : X ⟶ Y) :
    P C f ⋙ U Y ≅ U X ⋙ P A f :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

def pushforwardCochainComposition {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (K : CochainComplex (TopCat.Sheaf C X) ℕ) :
    ((P C g).mapHomologicalComplex (.up ℕ)).obj (((P C f).mapHomologicalComplex (.up ℕ)).obj K) ≅
      ((P C (f ≫ g)).mapHomologicalComplex (.up ℕ)).obj K :=
  (Functor.mapHomologicalComplexCompIso (modulePushforwardComposition f g) (.up ℕ)).app K

def additivePushforwardCochainComposition {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (K : CochainComplex (TopCat.Sheaf A X) ℤ) :
    ((P A g).mapHomologicalComplex (.up ℤ)).obj (((P A f).mapHomologicalComplex (.up ℤ)).obj K) ≅
      ((P A (f ≫ g)).mapHomologicalComplex (.up ℤ)).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (additivePushforwardComposition f g).app (K.X n))
    (fun i j _ => (additivePushforwardComposition f g).hom.naturality (K.d i j))

def underlyingPushforwardCochain {X Y : TopCat.{0}} (f : X ⟶ Y)
    (K : CochainComplex (TopCat.Sheaf C X) ℕ) :
    letI : (U X).PreservesZeroMorphisms := underlyingZero X
    letI : (U Y).PreservesZeroMorphisms := underlyingZero Y
    ((U Y).mapHomologicalComplex (.up ℕ)).obj
      (((P C f).mapHomologicalComplex (.up ℕ)).obj K) ≅
    ((P A f).mapHomologicalComplex (.up ℕ)).obj
      (((U X).mapHomologicalComplex (.up ℕ)).obj K) := by
  letI : (U X).PreservesZeroMorphisms := underlyingZero X
  letI : (U Y).PreservesZeroMorphisms := underlyingZero Y
  exact HomologicalComplex.Hom.isoOfComponents (fun n => (underlyingPushforward f).app (K.X n))
    (fun i j _ => (underlyingPushforward f).hom.naturality (K.d i j))

#print axioms pushforwardCochainComposition
#print axioms additivePushforwardCochainComposition
#print axioms underlyingPushforwardCochain

end
end MumfordUpstream.TopologicalCochainPushforward
