import MumfordUpstream.CartierLogOpenAffineSections
import MumfordUpstream.AlgebraicAffineResidueOffBoundary
import MumfordUpstream.SmoothAffineCrossingDescent

/-! Principal equations and the normal frame transport to an open
immersion. The auxiliary equation is a unit when its far boundary
has empty inverse image. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential Module
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

variable {X Y : Over complexBase} (f : X ⟶ Y) [IsOpenImmersion f.left] (U : X.left.affineOpens)

private abbrev V : Y.left.affineOpens := ⟨f.left ''ᵁ U.1, U.2.image_of_isOpenImmersion f.left⟩
private abbrev A := Γ(Y.left,(V f U).1)
private abbrev B := Γ(X.left,U.1)
private abbrev e := logOpenImageAlgEquiv f U.1

theorem principalIdeal_openImage (I : Y.left.IdealSheafData) (t : A f U)
    (hT : I.ideal (V f U) = Ideal.span {t}) :
    (I.comap f.left).ideal U = Ideal.span {e f U t} := by
  let e₀ := (f.left.appIso U.1).commRingCatIsoToRingEquiv
  rw [I.ideal_comap_of_isOpenImmersion f.left U]
  change (I.ideal (V f U)).comap e₀.symm = _
  rw [hT,← Ideal.map_symm,Ideal.map_span,Set.image_singleton,RingEquiv.symm_symm]
  rfl

theorem principalEquation_isUnit_of_comap_top (I : Y.left.IdealSheafData) (t : A f U)
    (hT : I.ideal (V f U) = Ideal.span {t}) (hI : I.comap f.left = ⊤) : IsUnit t := by
  have ht := principalIdeal_openImage f U I t hT
  rw [hI,Scheme.IdealSheafData.ideal_top] at ht
  have h := Ideal.span_singleton_eq_top.mp ht.symm
  have h' := h.map (e f U).symm.toMonoidHom
  change IsUnit ((e f U).symm (e f U t)) at h'
  rwa [AlgEquiv.symm_apply_apply] at h'

variable {ι : Type} [Fintype ι] (c : AffineCrossingData (A f U) ι)

def residueChartOnRegularOpen : AffineCrossingData (B U) ι := by
  let a := e f U
  let : Algebra (A f U) (B U) := a.toRingHom.toAlgebra
  let : IsScalarTower ℂ (A f U) (B U) := IsScalarTower.of_algebraMap_eq (fun z => (a.commutes z).symm)
  let : Algebra.Etale (A f U) (B U) := (RingHom.Etale.of_bijective (f := a.toRingHom) a.bijective).toAlgebra
  let d := c.etaleBaseChange (B := B U)
  exact AffineCrossingData.withoutBoundary d.frame d.normalIndex d.g d.normalDerivative d.normalRegular

theorem residueChartOnRegularOpen_normal :
    (residueChartOnRegularOpen f U c).g = e f U c.g := rfl

theorem residueChartOnRegularOpen_boundary :
    (residueChartOnRegularOpen f U c).t = 1 := rfl

#print axioms principalEquation_isUnit_of_comap_top
#print axioms residueChartOnRegularOpen_normal

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
