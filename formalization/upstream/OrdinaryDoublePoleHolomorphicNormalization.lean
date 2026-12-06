import MumfordUpstream.CartierDoublePoleComplementNormalization
import MumfordUpstream.OrdinaryDoublePoleGlobalRealization

/-! The native holomorphic realization has the chartwise inverse-square
coefficient in the exact algebraic-to-holomorphic cochain map. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open MumfordUpstream.CubicProjectiveExteriorSections
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local instance normalizedDoublePoleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable (Z : Over complexBase) {D : Scheme.{0}} (c : D ⟶ Z.left) [QuasiCompact c]
  (V : Z.left.Opens) (hV : ∀ x : D, c x ∉ V)

private abbrev I {X E : Scheme.{0}} (f : E ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule f
private abbrev P {X E : Scheme.{0}} (f : E ⟶ X) := Dual.Scheme.Modules.dualObj (I f)
private abbrev Q (q : ℕ) := exteriorModuleSheaf Z q ⊗ (P c ⊗ P c)
private abbrev B := Over.mk (V.ι ≫ Z.hom)

variable [IsIntegral (B Z V).left] [Smooth (B Z V).hom]

include hV in
theorem ordinaryDoublePoleGlobalHolomorphic_restrict_normalized
    (hI : Invertible.Scheme.Modules.IsInvertible (I c)) (q : ℕ) (s : Γ(Q Z c q,⊤))
    (U : Z.left.affineOpens) (W : V.toScheme.Opens) (hWU : V.ι ''ᵁ W ≤ U.1)
    (t : Γ(Z.left,U.1)) (htI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t)
    (u : Γ(Z.left,V.ι ''ᵁ W)ˣ) (hu : Z.left.presheaf.map (homOfLE hWU).op t = u.val)
    (hU : Function.Bijective (nativeExteriorSection Z q U.1)) (w : exteriorForms Z q (op U.1))
    (hw : (Q Z c q).val.map (homOfLE le_top).op s = ordinaryDoublePoleSectionEquiv c U t htI ht q hU w) :
    let A := B Z V
    let Y := V.ι ''ᵁ W
    let j := cartierComplementInclusion Z V
    let β := (homOfLE hWU).op
    let h := Open.SmoothForms.analyticOpen_mono A (le_top : W ≤ ⊤)
    let y : exteriorForms A q (op W) := ((V.ι.appIso W).hom (u⁻¹ : Γ(Z.left,Y)ˣ).val)^2 •
      ((Open.ExteriorPresheaf.exteriorOpenModuleMap j q (op W)) ((exteriorModulePresheaf Z q).map β w))
    Holomorphic.HolomorphicPullback.pullback (TopologicalSpace.Opens.inclusion h) (contMDiff_inclusion h) q
        (ordinaryDoublePoleGlobalHolomorphic Z c V hV hI q s) =
      (Algebraic.Holomorphic.openHolomorphicCochainMap A W).f q
        ((Exterior.Forms.exteriorFormsEquiv Γ(A.left,W) q).symm y) := by
  dsimp only
  let A := B Z V
  let Y := V.ι ''ᵁ W
  let j := cartierComplementInclusion Z V
  let β := (homOfLE hWU).op
  let i := (homOfLE (le_top : W ≤ ⊤)).op
  let a := (homOfLE (le_top : U.1 ≤ ⊤)).op
  let b := (homOfLE (le_top : Y ≤ ⊤)).op
  let L := Q Z c q
  let Ω := exteriorModuleSheaf A q
  let r := ordinaryDoublePoleGlobalAlgebraic Z c V hV hI q s
  let γ := AnalytifiedForm.exteriorToHolomorphicModuleSheafMap A q
  let f := (ordinaryDoublePoleComplementIso Z c V hV hI q).hom
  let y : exteriorForms A q (op W) := ((V.ι.appIso W).hom (u⁻¹ : Γ(Z.left,Y)ˣ).val)^2 •
    ((Open.ExteriorPresheaf.exteriorOpenModuleMap j q (op W)) ((exteriorModulePresheaf Z q).map β w))
  have h₁ : L.val.map b s = L.val.map β (ordinaryDoublePoleSectionEquiv c U t htI ht q hU w) := by
    have h : a ≫ β = b := Subsingleton.elim _ _
    rw [← h,L.val.map_comp]
    exact congrArg (L.val.map β) hw
  have h₂ : Ω.val.map i r = nativeExteriorSection A q W y := by
    have h := ordinaryDoublePoleGlobalAlgebraic_restrict Z c V hV hI q s W
    change Ω.val.map i r = f.val.app (op W) (L.val.map b s) at h
    rw [h,h₁]
    exact (ordinaryDoublePoleComplementIso_hom_normalized Z c V hV hI q U W hWU t htI ht u hu hU w).trans
      (nativeExteriorSection_smul A q W _ _).symm
  have h₃ := PresheafOfModules.naturality_apply γ.val i r
  have hc : nativeExteriorSection A q W y = AnalytifiedForm.exteriorFormSheafSection A W q
      ((Exterior.Forms.exteriorFormsEquiv Γ(A.left,W) q).symm y) := by
    unfold nativeExteriorSection AnalytifiedForm.exteriorFormSheafSection
    rw [LinearEquiv.apply_symm_apply]
  refine h₃.symm.trans ?_
  rw [h₂,hc]
  exact AnalytifiedForm.exteriorFormSheafSection_comparison A W q _

#print axioms ordinaryDoublePoleGlobalHolomorphic_restrict_normalized

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
