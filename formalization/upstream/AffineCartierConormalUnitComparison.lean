import MumfordUpstream.ModuleSheafificationUnitAffineComparison
import MumfordUpstream.AlgebraicConormalKernelOpenRestriction
import MumfordUpstream.AlgebraicAffineLogSheafificationUnit

/-! The actual global conormal-kernel unit is bijective on a
principal affine chart with free Kähler differentials. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite KaehlerDifferential
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.NumberTheory.PadicHodge.IntegralComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev Adj (X : Scheme.{0}) := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)

private def conormalKernelCongrStructure {Y E : Scheme.{0}} (c : E ⟶ Y)
    {f g : Y ⟶ complexBase} (h : f = g) (q : ℕ) :
    kernel (conormalWedgePresheaf (Over.mk f) c q) ≅
      kernel (conormalWedgePresheaf (Over.mk g) c q) := by
  subst g
  exact Iso.refl _

/-- The native unit is bijective on the actual affine open, because
it agrees under the open comparison with the affine conormal unit. -/
theorem conormalKernelUnit_bijective_of_affineCartierChart
    {A : Type} [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]
    (Z : Over complexBase) {E : Scheme.{0}} (c : E ⟶ Z.left)
    (f : Spec (.of A) ⟶ Z.left) [IsOpenImmersion f]
    (t : A) (ht : IsRegular t)
    (hBase : f ≫ Z.hom = (affineComplexScheme A).hom)
    (u : Spec (.of (Mumford.Cubic.hypersurfaceRing t)) ⟶ E)
    (H : IsPullback (affineDivisorSchemeInclusion A t) u f c) (q : ℕ) :
    Function.Bijective (((Adj Z.left).unit.app (kernel (conormalWedgePresheaf Z c q))).app
      (op (f ''ᵁ ⊤))) := by
  let Y := Spec (.of A)
  let P := kernel (conormalWedgePresheaf Z c q)
  let c₀ := affineDivisorSchemeInclusion A t
  let Q := kernel (conormalWedgePresheaf (affineComplexScheme A) c₀ q)
  let e : (openPresheafModulesRestrict f).obj P ≅ Q :=
    conormalKernelPresheafOpenRestrictionIso Z c f c₀ u H q ≪≫
      conormalKernelCongrStructure c₀ hBase q
  have hb : Function.Bijective (((Adj Y).unit.app Q).app (op ⊤)) := by
    let : IsIso (Module.SheafificationUnit.unit ℂ (affineComplexScheme A) Q (op ⊤)) :=
      affineConormalKernelSheafificationUnit_isIso A q t ht
    exact ConcreteCategory.bijective_of_isIso (Module.SheafificationUnit.unit ℂ
      (affineComplexScheme A) Q (op ⊤))
  exact moduleSheafificationUnit_bijective_of_openComparison f P Q e ⊤ hb

#print axioms conormalKernelUnit_bijective_of_affineCartierChart

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
