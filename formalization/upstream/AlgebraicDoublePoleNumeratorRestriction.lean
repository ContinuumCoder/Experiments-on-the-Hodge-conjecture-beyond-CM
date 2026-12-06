import MumfordUpstream.AlgebraicDoublePoleAffineNumerator
import MumfordUpstream.CartierIdealDualFrameRestriction

/-! The normalized numerator of an actual double pole transforms by
the inverse square of the Cartier equation's transition unit. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000

local instance doublePoleNumeratorRestrictionMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable {Z : Over complexBase} {D : Scheme.{0}} (c : D ⟶ Z.left) [QuasiCompact c]
  (U V : Z.left.affineOpens) (hVU : V.1 ≤ U.1)
  (t : Γ(Z.left,U.1)) (s : Γ(Z.left,V.1)) (u : Γ(Z.left,V.1)ˣ)
  (htI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t)
  (hsI : RingHom.ker (c.app V.1).hom = Ideal.span {s}) (hs : IsRegular s)

private abbrev P := Dual.Scheme.Modules.dualObj (SchemeIdealModule.BundleCycles.schemeIdealModule c)
private abbrev L (q : ℕ) := exteriorModuleSheaf Z q
private abbrev N (q : ℕ) := L (Z := Z) q ⊗ (P c ⊗ P c)

theorem ordinaryDoublePoleSectionEquiv_restrict (q : ℕ)
    (h : Z.left.presheaf.map (homOfLE hVU).op t = u.val * s)
    (hU : Function.Bijective (nativeExteriorSection Z q U.1))
    (hV : Function.Bijective (nativeExteriorSection Z q V.1)) (w : exteriorForms Z q (op U.1)) :
    (N c q).presheaf.map (homOfLE hVU).op (ordinaryDoublePoleSectionEquiv c U t htI ht q hU w) =
      ordinaryDoublePoleSectionEquiv c V s hsI hs q hV
        ((u⁻¹ : Γ(Z.left,V.1)ˣ).val^2 •
          (show exteriorForms Z q (op V.1) from (exteriorModulePresheaf Z q).map (homOfLE hVU).op w)) := by
  let α := (homOfLE hVU).op
  let P₀ := P c
  let wU := nativeExteriorSection Z q U.1 w
  let wV := nativeExteriorSection Z q V.1 ((exteriorModulePresheaf Z q).map α w)
  let pU : Γ(P₀,U.1) := affineCartierNormalizedDual c U t htI ht
  let pV : Γ(P₀,V.1) := affineCartierNormalizedDual c V s hsI hs
  let Q := (u⁻¹ : Γ(Z.left,V.1)ˣ).val
  let zU := TensorSections.tensorSection P₀ P₀ U.1 pU pU
  let zV := TensorSections.tensorSection P₀ P₀ V.1 pV pV
  have hw : (L (Z := Z) q).presheaf.map α wU = wV :=
    nativeExteriorSection_restrict Z q hVU w
  have hp : P₀.val.map α pU = Q • pV :=
    affineCartierNormalizedDual_restrict c U V hVU t s u htI ht hsI hs h
  have hZ : (P₀ ⊗ P₀).val.map α zU = Q^2 • zV := by
    rw [TensorSections.tensorSection_restrict P₀ P₀ hVU,hp,
      TensorSectionBilinear.tensorSection_smul_both,pow_two]
  rw [ordinaryDoublePoleSectionEquiv_apply,ordinaryDoublePoleSectionEquiv_apply]
  change (N c q).val.map α (TensorSections.tensorSection (L (Z := Z) q) (P₀ ⊗ P₀) U.1 wU zU) = _
  rw [TensorSections.tensorSection_restrict (L (Z := Z) q) (P₀ ⊗ P₀) hVU]
  change TensorSections.tensorSection (L (Z := Z) q) (P₀ ⊗ P₀) V.1
    ((L (Z := Z) q).presheaf.map α wU) ((P₀ ⊗ P₀).val.map α zU) = _
  rw [hw,hZ,nativeExteriorSection_smul]
  change TensorSections.tensorSection (L (Z := Z) q) (P₀ ⊗ P₀) V.1 wV (Q^2 • zV) =
    TensorSections.tensorSection (L (Z := Z) q) (P₀ ⊗ P₀) V.1 (Q^2 • wV) zV
  rw [TensorSectionBilinear.tensorSection_smul_left,TensorSectionBilinear.tensorSection_smul_right]

#print axioms ordinaryDoublePoleSectionEquiv_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
