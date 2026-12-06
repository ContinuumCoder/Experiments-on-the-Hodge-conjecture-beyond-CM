import MumfordUpstream.CartierPoleComplementRestriction
import MumfordUpstream.AlgebraicDoublePoleAffineNumerator

/-! On a chart meeting the genuine complement, the canonical double-pole
realization has the native numerator divided by the square of its equation. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open MumfordUpstream.CubicProjectiveExteriorSections
open MumfordUpstream.CubicProjectiveExteriorSectionsIso

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local instance doublePoleComplementMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable (Z : Over complexBase) {D : Scheme.{0}} (c : D ⟶ Z.left) [QuasiCompact c]
  (V : Z.left.Opens) (hV : ∀ x : D, c x ∉ V)

private abbrev I {X E : Scheme.{0}} (f : E ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule f
private abbrev P {X E : Scheme.{0}} (f : E ⟶ X) := Dual.Scheme.Modules.dualObj (I f)
private abbrev L (q : ℕ) := exteriorModuleSheaf Z q
private abbrev Q (q : ℕ) := L Z q ⊗ (P c ⊗ P c)
private abbrev VN := Over.mk (V.ι ≫ Z.hom)

include hV in
theorem ordinaryDoublePoleComplementIso_hom_normalized
    (hI : Invertible.Scheme.Modules.IsInvertible (I c)) (q : ℕ)
    (U : Z.left.affineOpens) (B : V.toScheme.Opens) (hBU : V.ι ''ᵁ B ≤ U.1)
    (t : Γ(Z.left,U.1)) (htI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t)
    (u : Γ(Z.left,V.ι ''ᵁ B)ˣ) (hu : Z.left.presheaf.map (homOfLE hBU).op t = u.val)
    (hU : Function.Bijective (nativeExteriorSection Z q U.1)) (w : exteriorForms Z q (op U.1)) :
    let W := V.ι ''ᵁ B
    let j := cartierComplementInclusion Z V
    let β := (homOfLE hBU).op
    let s := ordinaryDoublePoleSectionEquiv c U t htI ht q hU w
    (ordinaryDoublePoleComplementIso Z c V hV hI q).hom.val.app (op B)
        ((Q Z c q).val.map β s) =
    ((V.ι.appIso B).hom (u⁻¹ : Γ(Z.left,W)ˣ).val)^2 •
      nativeExteriorSection (VN Z V) q B
        ((Open.ExteriorPresheaf.exteriorOpenModuleMap j q (op B)) ((exteriorModulePresheaf Z q).map β w)) := by
  dsimp only
  let W := V.ι ''ᵁ B
  let j := cartierComplementInclusion Z V
  let β := (homOfLE hBU).op
  let s := ordinaryDoublePoleSectionEquiv c U t htI ht q hU w
  let a := affineCartierNormalizedDual c U t htI ht
  let b : Γ(P c,W) := (P c).val.map β a
  let w' : exteriorForms Z q (op W) := (exteriorModulePresheaf Z q).map β w
  let v := nativeExteriorSection Z q W w'
  let e := cartierPoleComplementFrameIso Z c V hV hI
  let r := (V.ι.appIso B).hom (u⁻¹ : Γ(Z.left,W)ˣ).val
  let : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion V.ι)
  let f := Exterior.OpenSheaf.exteriorOpenSheafIso j q
  have hs : (Q Z c q).val.map β s =
      TensorSections.tensorSection (L Z q) (P c ⊗ P c) W v (TensorSections.tensorSection (P c) (P c) W b b) := by
    unfold s
    rw [ordinaryDoublePoleSectionEquiv_apply,TensorSections.tensorSection_restrict]
    rw [TensorSections.tensorSection_restrict]
    have h : (L Z q).val.map β (nativeExteriorSection Z q U.1 w) = v :=
      nativeExteriorSection_restrict Z q hBU w
    exact congrArg (fun η => TensorSections.tensorSection (L Z q) (P c ⊗ P c) W η
      (TensorSections.tensorSection (P c) (P c) W b b)) h
  have hb : e.hom.val.app (op B) b = r :=
    cartierPoleComplementFrameIso_hom_normalized Z c V hV hI U B hBU t htI ht u hu
  have h := restrictDoubleTensorFrame_pure V.ι (L Z q) (P c) e B v b r hb
  let τ := restrictDoubleTensorFrame V.ι (L Z q) (P c) e
  change f.hom.val.app (op B) (τ.hom.val.app (op B) ((Q Z c q).val.map β s)) = _
  rw [hs,h,map_smul]
  exact congrArg (fun z : Γ(exteriorModuleSheaf (VN Z V) q,B) => r^2 • z)
    (nativeExteriorSection_openImmersion j q B w')

#print axioms ordinaryDoublePoleComplementIso_hom_normalized

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
