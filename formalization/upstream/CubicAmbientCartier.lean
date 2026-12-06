import MumfordUpstream.CubicAlgebraicDivisorGlobal
import OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle

/-! The original cubic is an effective Cartier divisor in the compact ambient scheme. -/

namespace MumfordUpstream.CubicAmbientSimplePoleVanishing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicDivisorCharts CubicAlgebraicDivisorOverlap CubicAlgebraicDivisorGlobal
open Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.Divisors.LineBundles

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev Cartier {X D : Scheme.{0}} (f : D ⟶ X) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals f

private theorem regular_ringIso {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (t : R) (ht : IsRegular t) : IsRegular (e t) := by
  constructor
  · intro a b h
    apply e.symm.injective
    apply ht.left
    simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg e.symm h
  · intro a b h
    apply e.symm.injective
    apply ht.right
    simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg e.symm h

set_option backward.isDefEq.respectTransparency false in
private theorem chartEquationOnAmbient {X D X' D' : Scheme.{0}}
    (f : D ⟶ X) (f' : D' ⟶ X') (g : X' ⟶ X) (j : D' ⟶ D)
    [IsOpenImmersion g] [QuasiCompact f] [QuasiCompact f'] (H : IsPullback f' j g f)
    (U : X'.affineOpens) (t : Γ(X', U.1))
    (hk : RingHom.ker (f'.app U.1).hom = Ideal.span {t}) :
    let V : X.affineOpens := ⟨g ''ᵁ U.1, U.2.image_of_isOpenImmersion g⟩
    let T := (g.appIso U.1).inv.hom t
    RingHom.ker (f.app V.1).hom = Ideal.span {T} := by
  dsimp only
  let V : X.affineOpens := ⟨g ''ᵁ U.1, U.2.image_of_isOpenImmersion g⟩
  let e := (g.appIso U.1).commRingCatIsoToRingEquiv
  let I := f.ker.ideal V
  have hI : f'.ker.ideal U = I.comap e.symm :=
    AlgebraicGeometry.Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f f' j g H U
  have hJ : f'.ker.ideal U = Ideal.span {t} := (Scheme.Hom.ker_apply f' U).trans hk
  have hE : I = Ideal.map e.symm (f'.ker.ideal U) :=
    (Ideal.map_comap_of_surjective e.symm e.symm.surjective I).symm.trans (congrArg (Ideal.map e.symm) hI.symm)
  refine (Scheme.Hom.ker_apply f V).symm.trans (hE.trans ?_)
  rw [hJ, Ideal.map_span, Set.image_singleton]
  rfl

theorem globalCubicCartier (A : CubicCoefficients ℂ) : Cartier (cubicDivisorToAmbient A) := by
  intro x
  have hx : x ∈ finiteOpen ⊔ infinityOpen := baseOpens_cover.symm ▸ (show x ∈ (⊤ : cubicAmbientScheme.Opens) from trivial)
  have hcover : ∃ j, x ∈ (chartImmersion j).opensRange := hx.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  obtain ⟨j, y, rfl⟩ := hcover
  let F := cubicChartForm A j
  let f := cubicDivisorToAmbient A
  let f' := chartDivisorInclusion A j
  let g := chartImmersion j
  let p := divisorChartImmersion A j
  obtain ⟨U, hy, t, ht, hk⟩ := cubicChartImmersion_regularPrincipal F (cubicChartForm_ne_zero A j) y
  let V : cubicAmbientScheme.affineOpens := ⟨g ''ᵁ U.1, U.2.image_of_isOpenImmersion g⟩
  let e := (g.appIso U.1).commRingCatIsoToRingEquiv
  exact ⟨V, ⟨y, hy, rfl⟩, e.symm t, regular_ringIso e.symm t ht,
    chartEquationOnAmbient f f' g p (divisorChart_isPullback A j).flip U t hk⟩

#print axioms globalCubicCartier

end
end MumfordUpstream.CubicAmbientSimplePoleVanishing
