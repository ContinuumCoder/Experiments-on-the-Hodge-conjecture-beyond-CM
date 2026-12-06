import MumfordUpstream.LocalSchemeSheafification
import OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.PullbackComposition

/-! Pullback of global sections of the actual algebraic differential sheaves,
including its compatibility with pullback of symbols before sheafification. -/

namespace MumfordUpstream.NativeGlobalFormPullback

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

abbrev FormSection (X : Over complexBase) (n : ℤ) : ModuleCat.{0} ℂ :=
  ((Algebraic.Sheaves.algebraicDeRhamSheafComplexInt X).X n).obj.obj (op ⊤)

abbrev RawSection (X : Over complexBase) (n : ℤ) : ModuleCat.{0} ℂ :=
  ((Algebraic.Sheaves.deRhamPresheafComplexInt X).X n).obj (op ⊤)

def formSectionPullback {X Y : Over complexBase} (f : X ⟶ Y) (n : ℤ) :
    FormSection Y n ⟶ FormSection X n :=
  ((OpenForms.deRhamSheafDirectImageInt f).f n).hom.app (op ⊤)

def rawSectionPullback {X Y : Over complexBase} (f : X ⟶ Y) (n : ℤ) :
    RawSection Y n ⟶ RawSection X n :=
  ((OpenForms.presheafComplexPullbackInt f).f n).app (op ⊤)

def rawToFormSection (X : Over complexBase) (n : ℤ) : RawSection X n ⟶ FormSection X n :=
  (toSheafify (Opens.grothendieckTopology X.left)
    ((Algebraic.Sheaves.deRhamPresheafComplexInt X).X n)).app (op ⊤)

theorem formSectionPullback_comp {X Y Z : Over complexBase} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℤ) :
    formSectionPullback g n ≫ formSectionPullback f n =
      formSectionPullback (f ≫ g) n := by
  have h := congrArg (fun u => ((u.f n).hom.app (op ⊤)))
    (Algebraic.PullbackComposition.deRhamSheafDirectImageInt_comp f g)
  exact h

theorem rawToFormSection_pullback {X Y : Over complexBase} (f : X ⟶ Y) (n : ℤ) :
    rawToFormSection Y n ≫ formSectionPullback f n =
      rawSectionPullback f n ≫ rawToFormSection X n := by
  have h := congrArg (fun u => (u.f n).app (op ⊤))
    (Algebraic.PullbackComposition.deRhamSheafDirectImageInt_unit f)
  exact h

def localFormSectionIso (B : Type) [CommRing B] [IsLocalRing B]
    (s : Spec (.of B) ⟶ complexBase) (n : ℤ) :
    RawSection (Over.mk s) n ≅ FormSection (Over.mk s) n := by
  have : IsIso (rawToFormSection (Over.mk s) n) :=
    LocalSchemeSheafification.localSpec_sheafify_app_top_isIso B _
  exact asIso (rawToFormSection (Over.mk s) n)

#print axioms formSectionPullback_comp
#print axioms rawToFormSection_pullback
#print axioms localFormSectionIso

end
end MumfordUpstream.NativeGlobalFormPullback
