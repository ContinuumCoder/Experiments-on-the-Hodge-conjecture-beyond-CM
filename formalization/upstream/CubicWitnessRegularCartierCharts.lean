import MumfordUpstream.CubicWitnessRegularLogCharts
import MumfordUpstream.AffineCrossingSectionCoordinates
import MumfordUpstream.AffineCartierClosedChartGeometry
import MumfordUpstream.AffineCartierKernelFrame
import MumfordUpstream.CartierPrincipalOpenRegularCompatibility

/-! Normalized affine logarithmic charts on the actual smooth witness pair. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite KaehlerDifferential
open Mumford.Cubic MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000
set_option maxRecDepth 15000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev I := i.ker
private abbrev E : Y.left.IdealSheafData := ⊤

local instance sectionComplex (W : Y.left.Opens) : Algebra ℂ Γ(Y.left,W) :=
  specSectionScalarAlgebra Y.hom W

/-- Every point on the original divisor admits a normalized principal-equation
chart in the actual affine section ring of its ambient. -/
theorem exists_witnessRegularNormalCartierChart (x : D.left) :
    ∃ (U : AffineLogDifferentialChart Y I) (k : Fin U.frameSize),
      i x ∈ U.U.1 ∧ KaehlerDifferential.D ℂ Γ(Y.left,U.U.1) U.t = U.frame k := by
  have hxE : i x ∉ E.support := by
    rw [show E = ⊤ from rfl, Scheme.IdealSheafData.support_top]
    exact fun h => h
  let : Smooth (i ≫ Y.hom) := (Over.w witnessRegularDivisorInclusion).symm ▸
    (inferInstance : Smooth D.hom)
  obtain ⟨V,hV,g,hg,hI₀⟩ := witnessRegularDivisorInclusion_cartier (i x)
  obtain ⟨A,_,ι,_,_,z,j,hj,hx,hjC,hjG,ht,_⟩ :=
    MumfordUpstream.exists_smoothZariskiResidue_offBoundary Y i E x hxE V hV g hg
      ((Scheme.Hom.ker_apply i V).trans hI₀)
  let : IsOpenImmersion j := hj
  obtain ⟨U,hU,z',hI,_,_⟩ := zariskiCrossing_in_sectionCoordinates Y I E z j hjC hjG ht
  let A' := Γ(Y.left,U.1)
  let e := Fintype.equivFin ι
  let b := z'.frame.reindex e
  let : Module.Free A' Ω[A'⁄ℂ] := Module.Free.of_basis b
  have hI' : conormalIdeal Y I.subschemeι (op U.1) = Ideal.span {z'.g} := by
    change RingHom.ker (I.subschemeι.app U.1).hom = _
    rw [← Scheme.Hom.ker_apply I.subschemeι U, Scheme.IdealSheafData.ker_subschemeι]
    exact hI
  let W : AffineLogDifferentialChart Y I :=
    { U := U
      t := z'.g
      regular := z'.normalRegular
      principal := hI
      frameSize := Fintype.card ι
      frame := b
      unit_bijective := fun n => by
        let e₀ := conormalKernelSectionEquiv Y I.subschemeι n (op U.1) z'.g hI' z'.normalRegular
        let v := ((PresheafOfModules.sheafificationAdjunction
          (𝟙 Y.left.ringCatSheaf.obj)).unit.app (kernel (conormalWedgePresheaf Y I.subschemeι n))).app (op U.1)
        let a := conormalKernelSheafFrame Y I.subschemeι n U.1 z'.g hI' z'.normalRegular
        have ha : (fun w : conormalKernelAt Y I.subschemeι n (op U.1) => v w) = a ∘ e₀.symm := by
          funext w
          change v w = v (e₀ (e₀.symm w))
          rw [e₀.apply_symm_apply]
        change Function.Bijective (fun w : conormalKernelAt Y I.subschemeι n (op U.1) => v w)
        rw [ha]
        exact (conormalKernelSheafFrame_bijective Y I.subschemeι U n z'.g hI' z'.normalRegular).comp
          e₀.symm.bijective }
  have hxU : i x ∈ U.1 := by
    change i x ∈ (U.1 : Set Y.left)
    rw [hU]
    exact hx
  refine ⟨W,e z'.normalIndex,hxU,?_⟩
  change KaehlerDifferential.D ℂ A' z'.g = b (e z'.normalIndex)
  rw [z'.normalDerivative]
  simp [b]

#print axioms exists_witnessRegularNormalCartierChart

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

