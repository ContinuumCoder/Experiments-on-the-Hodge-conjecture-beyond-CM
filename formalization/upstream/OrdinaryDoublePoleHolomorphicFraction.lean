import MumfordUpstream.OrdinaryDoublePoleHolomorphicNormalization
import MumfordUpstream.HolomorphicExteriorImageRestriction
import MumfordUpstream.CartierComplementUnit

/-! Evaluate the global pole on a genuine complement chart as a holomorphic
numerator multiplied by the reciprocal square regular function. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti Open
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open MumfordUpstream.CubicProjectiveExteriorSections
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

local instance ordinaryFractionMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable (Z : Over complexBase) {D : Scheme.{0}} (c : D ⟶ Z.left) [IsClosedImmersion c]
  (V : Z.left.Opens) (hV : ∀ x : D, c x ∉ V)

private abbrev I {X E : Scheme.{0}} (f : E ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule f
private abbrev P {X E : Scheme.{0}} (f : E ⟶ X) := Dual.Scheme.Modules.dualObj (I f)
private abbrev Q (q : ℕ) := exteriorModuleSheaf Z q ⊗ (P c ⊗ P c)
private abbrev B := Over.mk (V.ι ≫ Z.hom)

variable [IsIntegral Z.left] [Smooth Z.hom] [IsIntegral (B Z V).left] [Smooth (B Z V).hom]

include hV in
/-- The restricted normalized Cartier coefficient is a unit and has
the expected inverse-square regular function. -/
def ordinaryDoublePoleComplementUnit (U : Z.left.affineOpens) (W : V.toScheme.Opens) (hWU : V.ι ''ᵁ W ≤ U.1)
    (t : Γ(Z.left,U.1)) (htI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) : Γ(Z.left,V.ι ''ᵁ W)ˣ :=
  (isUnit_cartierEquation_restrict_offDivisor c U (V.ι ''ᵁ W) hWU
    (fun d hd => hV d (V.opensRange_ι ▸ V.ι.image_le_opensRange W hd)) t htI).unit

include hV in
theorem ordinaryDoublePoleComplementReciprocal_eval (U : Z.left.affineOpens) (W : V.toScheme.Opens)
    (hWU : V.ι ''ᵁ W ≤ U.1) (t : Γ(Z.left,U.1)) (htI : RingHom.ker (c.app U.1).hom = Ideal.span {t})
    (x : AffineIsoEvaluation.analyticOpen (B Z V) W) :
    let j := cartierComplementInclusion Z V
    let u := ordinaryDoublePoleComplementUnit Z c V hV U W hWU t htI
    let φ := EvaluationNaturality.analyticOpenMap j U.1 W (fun _ hx => hWU ⟨_,hx,rfl⟩)
    AffineIsoEvaluation.sectionEvaluationOn (B Z V) W ((V.ι.appIso W).hom (↑u⁻¹ : Γ(Z.left,V.ι ''ᵁ W))) x =
      (AffineIsoEvaluation.sectionEvaluationOn Z U.1 t (φ x))⁻¹ := by
  dsimp only
  let A := B Z V
  let j := cartierComplementInclusion Z V
  let u := ordinaryDoublePoleComplementUnit Z c V hV U W hWU t htI
  let h : W ≤ j.left ⁻¹ᵁ U.1 := fun _ hx => hWU ⟨_,hx,rfl⟩
  let f := EvaluationNaturality.analyticOpenMap j U.1 W h
  let g := (V.ι.appIso W).hom.hom
  let φ := AffineIsoEvaluation.sectionEvaluationOn A W
  have hT : g u.val = j.left.appLE U.1 W h t := by
    have hu : (Z.left.presheaf.map (homOfLE hWU).op t) = u.val := (IsUnit.unit_spec _).symm
    rw [← hu]
    change (Z.left.presheaf.map (homOfLE hWU).op ≫ (V.ι.appIso W).hom) t = _
    rw [V.ι.appIso_hom',V.ι.map_appLE]
    rfl
  have hval := EvaluationNaturality.sectionEvaluationOn_appLE j U.1 W h t x
  have hg : g (↑u⁻¹ : Γ(Z.left,V.ι ''ᵁ W)) * g u.val = (1 : Γ(A.left,W)) :=
    (g.map_mul _ _).symm.trans ((congrArg g u.inv_mul).trans g.map_one)
  have H : φ (g (↑u⁻¹ : Γ(Z.left,V.ι ''ᵁ W))) x * (AffineIsoEvaluation.sectionEvaluationOn Z U.1 t) (f x) = 1 := by
    rw [← hval,← hT,← ContinuousMap.mul_apply,← map_mul,hg,map_one]
    rfl
  rw [mul_comm] at H
  exact (inv_eq_of_mul_eq_one_right H).symm

include hV in
theorem ordinaryDoublePoleGlobalHolomorphic_restrict_fraction
    (hI : Invertible.Scheme.Modules.IsInvertible (I c)) (q : ℕ) (s : Γ(Q Z c q,⊤))
    (U : Z.left.affineOpens) (W : V.toScheme.Opens) (hWU : V.ι ''ᵁ W ≤ U.1)
    (t : Γ(Z.left,U.1)) (htI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t)
    (hU : Function.Bijective (nativeExteriorSection Z q U.1)) (w : exteriorForms Z q (op U.1))
    (hw : (Q Z c q).val.map (homOfLE le_top).op s = ordinaryDoublePoleSectionEquiv c U t htI ht q hU w) :
    let A := B Z V
    let j := cartierComplementInclusion Z V
    let u := ordinaryDoublePoleComplementUnit Z c V hV U W hWU t htI
    let r := (V.ι.appIso W).hom (↑u⁻¹ : Γ(Z.left,V.ι ''ᵁ W))
    let h := SmoothForms.analyticOpen_mono A (le_top : W ≤ ⊤)
    let φ := EvaluationNaturality.analyticOpenMap j U.1 W (fun _ hx => hWU ⟨_,hx,rfl⟩)
    Holomorphic.HolomorphicPullback.pullback (Opens.inclusion h) (contMDiff_inclusion h) q
        (ordinaryDoublePoleGlobalHolomorphic Z c V hV hI q s) =
      Holomorphic.RegularSections.regularHolomorphicSectionMap A W (r^2) •
        Holomorphic.HolomorphicPullback.pullback φ (analyticOpenMap_holomorphic j U.1 W hWU) q
          (exteriorHolomorphicReadout Z U.1 q w) := by
  dsimp only
  let A := B Z V
  let j := cartierComplementInclusion Z V
  let u := ordinaryDoublePoleComplementUnit Z c V hV U W hWU t htI
  let r := (V.ι.appIso W).hom (↑u⁻¹ : Γ(Z.left,V.ι ''ᵁ W))
  let w' : exteriorForms A q (op W) := Open.ExteriorPresheaf.exteriorOpenModuleMap j q (op W)
     ((exteriorModulePresheaf Z q).map (homOfLE hWU).op w)
  have hu : Z.left.presheaf.map (homOfLE hWU).op t = u.val := (IsUnit.unit_spec _).symm
  have hn := ordinaryDoublePoleGlobalHolomorphic_restrict_normalized Z c V hV hI q s U W hWU t htI ht u hu hU w hw
  have hs : exteriorHolomorphicReadout A W q (r^2 • w') =
      Holomorphic.RegularSections.regularHolomorphicSectionMap A W (r^2) • exteriorHolomorphicReadout A W q w' := by
    change Holomorphic.CoefficientLinearity.exteriorToHolomorphicFormMap A W q (r^2 • w') = _
    exact (Holomorphic.CoefficientLinearity.exteriorToHolomorphicFormMap A W q).map_smulₛₗ (r^2) w'
  refine hn.trans (hs.trans ?_)
  exact congrArg (fun z => Holomorphic.RegularSections.regularHolomorphicSectionMap A W (r^2) • z)
    (exteriorHolomorphicReadout_openImage j U.1 W hWU q w)

#print axioms ordinaryDoublePoleGlobalHolomorphic_restrict_fraction

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
