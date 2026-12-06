import MumfordUpstream.ConormalKernelPullbackFrame
import MumfordUpstream.ConormalKernelPullbackSections
import OAI.AlgebraicGeometry.Divisors.LineBundles.Module.SectionPullbackComposition

/-! The actual conormal kernel map sends the literal pulled-back
numerator frame to the frame of the pulled-back ideal. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Module.SectionPullbackComposition.BundleCycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

attribute [local instance] sectionAlgebra

private abbrev K {Z : Over complexBase} {D : Scheme.{0}} (i : D ⟶ Z.left) (q : ℕ) :=
  kernel (conormalWedgePresheaf Z i q)
private abbrev adj (Z : Over complexBase) :=
  PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)
private abbrev S {Z : Over complexBase} {D : Scheme.{0}} (i : D ⟶ Z.left) (q : ℕ) :=
  (PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)).obj (K i q)

/-- A numerator in a regular principal frame gives the native
section of the sheafified conormal kernel. -/
def conormalKernelSheafFrame (Z : Over complexBase) {D : Scheme.{0}} (c : D ⟶ Z.left)
    (q : ℕ) (U : Z.left.Opens) (t : sectionRing Z (op U))
    (hI : conormalIdeal Z c (op U) = Ideal.span {t}) (ht : IsRegular t) :
    logNumeratorLattice (K := ℂ) q t →ₗ[sectionRing Z (op U)] Γ(S c q,U) :=
  (((adj Z).unit.app (K c q)).app (op U)).hom.comp
    (conormalKernelSectionEquiv Z c q (op U) t hI ht).toLinearMap

/-- The map on the actual conormal sheaf computes pullback in each
principal numerator frame, after restriction to the chosen open. -/
theorem conormalKernelSheafPullback_frame
    {X Y : Over complexBase} {E E' : Scheme.{0}}
    (c : E ⟶ Y.left) (d : E' ⟶ X.left) (f : X ⟶ Y) (g : E' ⟶ E)
    (h : g ≫ c = d ≫ f.left) {U : Y.left.Opens} {V : X.left.Opens} (i : V ≤ f.left ⁻¹ᵁ U)
    (q : ℕ) (t : sectionRing Y (op U))
    (hI : conormalIdeal Y c (op U) = Ideal.span {t}) (ht : IsRegular t)
    (hJ : conormalIdeal X d (op V) = Ideal.span {conormalChartCoefficient f i t})
    (hs : IsRegular (conormalChartCoefficient f i t)) (w : logNumeratorLattice (K := ℂ) q t) :
    letI : Algebra (sectionRing Y (op U)) (sectionRing X (op V)) :=
      (conormalChartCoefficient f i).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (sectionRing Y (op U)) (sectionRing X (op V)) :=
      IsScalarTower.of_algebraMap_eq (fun z => (conormalChartCoefficient f i).commutes z |>.symm)
    (conormalKernelSheafPullback c d f g h q).app V
      (moduleSectionPullbackToOpen f.left (S c q) U V i (conormalKernelSheafFrame Y c q U t hI ht w)) =
    conormalKernelSheafFrame X d q V (conormalChartCoefficient f i t) hJ hs
      (logNumeratorRestriction (K := ℂ) (B := sectionRing X (op V)) q t w) := by
  let m := conormalKernelSheafPullback c d f g h q
  let r := (homOfLE i).op
  let z := conormalKernelSectionEquiv Y c q (op U) t hI ht w
  let a := ((adj Y).unit.app (K c q)).app (op U) z
  let b := ((Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app (S c q)).val.app (op U) a
  let b' := (conormalKernelPresheafToPushforward c d f g h q).app (op U) z
  have hm := PresheafOfModules.naturality_apply m.val r b
  have hu := conormalKernelSheafPullback_native c d f g h q U z
  have hn := PresheafOfModules.naturality_apply ((adj X).unit.app (K d q)) r b'
  have hw := conormalKernelPresheafToPushforward_frame c d f g h i q t hI ht hJ hs w
  change m.val.app (op V) (((Scheme.Modules.pullback f.left).obj (S c q)).val.map r b) = _
  exact hm.trans ((congrArg ((S d q).val.map r) hu).trans
    (hn.symm.trans (congrArg (((adj X).unit.app (K d q)).app (op V)) hw)))

#print axioms conormalKernelSheafPullback_frame

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
