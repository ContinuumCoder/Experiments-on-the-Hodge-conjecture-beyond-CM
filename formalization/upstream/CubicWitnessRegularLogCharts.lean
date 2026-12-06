import MumfordUpstream.CubicWitnessRegularComplementScheme
import MumfordUpstream.SmoothSchemeResidueOffBoundary
import MumfordUpstream.CubicAmbientCartier
import MumfordUpstream.AffineEtaleRegularPrincipal

/-! The common regular witness pair has adapted affine charts with one
actual logarithmic equation and no exceptional boundary. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicAlgebraicAnalyticEquations
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Divisors.LineBundles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

private abbrev W := witnessRegularAmbientOver
private abbrev X := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev c := cubicDivisorToAmbient witnessCoefficients

/-- Pulling the original regular principal cubic ideal to the common open
gives the literal Cartier ideal of the regular divisor there. -/
theorem witnessRegularDivisorInclusion_cartier :
    Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i := by
  have hi : i.ker = c.ker.comap witnessRegularAmbientInclusion.left := by
    let P := isPullback_morphismRestrict c witnessModelOutside
    have h : P.isoPullback.hom ≫ pullback.fst witnessModelOutside.ι c = i := P.isoPullback_hom_fst
    rw [← h,Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion c witnessModelOutside.ι
  intro x
  obtain ⟨U,hU,t,ht,hC⟩ := CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients
    (witnessRegularAmbientInclusion.left x)
  obtain ⟨V,hV,g,hg,hI⟩ := regularPrincipalIdeal_comap_openImmersion c.ker
    witnessRegularAmbientInclusion.left x hU t ht ((Scheme.Hom.ker_apply c U).trans hC)
  exact ⟨V,hV,g,hg,((Scheme.Hom.ker_apply i V).symm.trans (by rw [hi])).trans hI⟩

/-- Charts used for the single-divisor logarithmic comparison on the
common regular cubic pair. The other equation is the unit one. -/
theorem witnessRegularDivisor_logarithmic_chart (x : X.left) :
    ∃ (A : CommRingCat.{0}) (_ : Algebra ℂ A) (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι)
      (z : AffineCrossingData A ι) (j : Spec A ⟶ W.left),
      IsOpenImmersion j ∧ i x ∈ Set.range j ∧
      j ≫ W.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ∧
      i.ker.comap j = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {z.g})))).ker ∧
      z.t = 1 ∧ ∀ n, (z.logResidueShortComplex n).ShortExact := by
  let E : W.left.IdealSheafData := ⊤
  have hE : i x ∉ E.support := by
    rw [show E = ⊤ from rfl,Scheme.IdealSheafData.support_top]
    exact fun h => h
  have hS : Smooth (i ≫ W.hom) := (Over.w witnessRegularDivisorInclusion).symm ▸
    (inferInstance : Smooth X.hom)
  let : Smooth (i ≫ W.hom) := hS
  obtain ⟨V,hV,g,hg,hI⟩ := witnessRegularDivisorInclusion_cartier (i x)
  obtain ⟨A,_,ι,_,_,z,j,hj,hx,hjC,hjG,_,ht,hExact⟩ :=
    exists_smoothZariskiResidue_offBoundary W i E x hE V hV g hg
      ((Scheme.Hom.ker_apply i V).trans hI)
  exact ⟨A,inferInstance,ι,inferInstance,inferInstance,z,j,hj,hx,hjC,hjG,ht,hExact⟩

#print axioms witnessRegularDivisorInclusion_cartier
#print axioms witnessRegularDivisor_logarithmic_chart

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
