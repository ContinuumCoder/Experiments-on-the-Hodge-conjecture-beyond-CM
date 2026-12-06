import MumfordUpstream.CartierResidueOpenChartTransport
import MumfordUpstream.CartierCrossingResidueOverlap
import MumfordUpstream.CartierLogOpenAffineBasis
import MumfordUpstream.CartierLogOpenUnitNumerator
import MumfordUpstream.CartierLogNormalizedOpenRestriction

/-! Both logarithmic sections are represented by the same fraction.
On the smaller chart the auxiliary equation is a unit, so its inverse
is absorbed in the numerator before applying residue. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5400000
set_option maxRecDepth 16000

attribute [local instance] OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.sectionAlgebra

private abbrev Inv {X E : Scheme.{0}} (c : E ⟶ X) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)

variable {X Y : Over complexBase} (f : X ⟶ Y) [IsOpenImmersion f.left] [Smooth X.hom]
  {C D : Scheme.{0}} (i : C ⟶ Y.left) (j : D ⟶ X.left)
  (E : Y.left.IdealSheafData) (F : X.left.IdealSheafData) (U : X.left.affineOpens)

private abbrev V : Y.left.affineOpens := ⟨f.left ''ᵁ U.1,U.2.image_of_isOpenImmersion f.left⟩
private abbrev A := Γ(Y.left,(V f U).1)
private abbrev B := Γ(X.left,U.1)
private abbrev e := logOpenImageAlgEquiv f U.1
private abbrev I := i.ker * E
private abbrev J := j.ker * F

variable {ι : Type} [Fintype ι] [LinearOrder ι]
  (c : AffineCrossingData (A f U) ι)
  (hg : i.ker.ideal (V f U) = Ideal.span {c.g})
  (ht : E.ideal (V f U) = Ideal.span {c.t})

private def oldChart : CartierCrossingSectionChart Y i E :=
  ⟨V f U,ι,inferInstance,inferInstance,c,hg,ht⟩

private abbrev d := residueChartOnRegularOpen f U c

variable (hg' : j.ker.ideal U = Ideal.span {(d f U c).g})
  (ht' : F.ideal U = Ideal.span {(d f U c).t})

private def newChart : CartierCrossingSectionChart X j F :=
  ⟨U,ι,inferInstance,inferInstance,d f U c,hg',ht'⟩

variable (hI : Inv (I i E).subschemeι) (hJ : Inv (J j F).subschemeι)
  (hIJ : J j F = (I i E).comap f.left)
  (hB : TopologicalSpace.Opens.IsBasis (Set.range (fun W : CartierLogOpenAffineChart
    (C := I i E) (D := J j F) f => W.key.1)))

private def comparisonChart : CartierLogOpenAffineChart (C := I i E) (D := J j F) f := by
  let L := (oldChart f i E U c hg ht).additional.total
  exact CartierLogOpenAffineChart.ofPrincipalImage f hIJ U (c.g*c.t)
    (c.normalRegular.mul c.boundaryRegular) L.principal L.frame L.unit_bijective
    (ordinaryFrame_bijective L)

include hIJ in
theorem cartierResidueOpen_inputNumerator (q : ℕ) (s : (A f U)ˣ) (hs : c.t = (s : A f U))
    (w : logNumeratorLattice (K := ℂ) q (c.g*c.t)) :
    ∃ w' : logNumeratorLattice (K := ℂ) q ((d f U c).g*(d f U c).t),
      w'.val = (e f U) (↑(s⁻¹) : A f U) • exteriorFormsEquivOfAlgEquiv (e f U) q w.val ∧
      (cartierLogNormalizedOpenRestrictionIso f hI hJ hB q).hom.val.app (op U.1)
        ((oldChart f i E U c hg ht).additional.total.sections hI q w) =
        (newChart f j F U c hg' ht').additional.total.sections hJ q w' := by
  let a := (oldChart f i E U c hg ht).additional.total
  let b := (newChart f j F U c hg' ht').additional.total
  let L := comparisonChart f i j E F U c hg ht hIJ
  let u := Units.map (e f U).toMonoidHom s
  let x := logNumeratorEquivOfAlgEquiv (e f U) q (c.g*c.t) w
  have hg₀ : (d f U c).g = e f U c.g := residueChartOnRegularOpen_normal f U c
  have ht₀ : (d f U c).t = 1 := residueChartOnRegularOpen_boundary f U c
  have he : (e f U) (c.g*c.t) = (u : B U)*((d f U c).g*(d f U c).t) := by
    rw [map_mul,hg₀,ht₀,mul_one,hs]
    exact mul_comm _ _
  obtain ⟨w',hw⟩ := exists_scaled_logNumerator q u he x
  have hw₀ : exteriorFormsEquivOfAlgEquiv (e f U) q w.val = (u : B U) • w'.val := hw
  refine ⟨w',?_,?_⟩
  · rw [hw₀,smul_smul]
    change w'.val = (↑(u⁻¹) * ↑u : B U) • w'.val
    rw [← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
  · change (cartierLogNormalizedOpenRestrictionIso f hI hJ hB q).hom.val.app (op L.key.1)
        (L.sourceNumerator hI q w) = b.sections hJ q w'
    rw [cartierLogNormalizedOpenRestrictionIso_app]
    exact L.restrictSections_changedGenerator hI hJ q _ u b.conormal_principal
      b.regular he w w' hw₀

#print axioms cartierResidueOpen_inputNumerator

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
