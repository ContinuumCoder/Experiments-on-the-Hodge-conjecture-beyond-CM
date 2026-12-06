import MumfordUpstream.AffinePrincipalComplexPoints
import MumfordUpstream.AffineNormalizedNormalEvaluation
import MumfordUpstream.HolomorphicNormalChartCoefficients

/-! Normal coordinates on the native smooth affine scheme manifold, with
the chosen algebraic equation retained as the literal normal coordinate. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.SmoothAffineGlobalCoordinates.Constructions.Spec
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open OAI.Geometry.ComplexTorus.RiemannProjectivity
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

variable (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A]

private abbrev X := AffineComplexPoints.affineSchemeOver ℂ A
private abbrev V := Fin (genericDifferentialRank ℂ A) → ℂ
private abbrev M := schemeComplexPoints (X A)
private abbrev I := RegularSmoothness.NativeModel (X A)

/-- Every point in a smooth integral affine chart with an adapted frame
has genuine holomorphic normal coordinates cut out by the given equation. -/
theorem exists_nativeAffinePrincipal_analyticNormalChart {ι : Type} (b : Basis ι A Ω[A⁄ℂ]) (i : ι)
    (g : A) (hg : D ℂ A g = b i) (x : M A) :
    ∃ d : V A →L[ℂ] ℂ, Function.Surjective d ∧
    ∃ Q : OpenPartialHomeomorph (M A) (d.ker × ℂ), x ∈ Q.source ∧
      (∀ y ∈ Q.source, (Q y).2 = RegularFunctions.globalEvaluation y (affineTopEquation A g)) ∧
      ContMDiffOn 𝓘(ℂ,I A) 𝓘(ℂ,d.ker × ℂ) ω Q Q.source ∧
      ContMDiffOn 𝓘(ℂ,d.ker × ℂ) 𝓘(ℂ,I A) ω Q.symm Q.target := by
  let h := affineSchemePointHomeomorph A
  let y := h.symm x
  obtain ⟨e,he,hy⟩ := SmoothSchemeManifold.exists_smoothDomain_affineRegularChart y
  let d := fderiv ℂ (fun z => e.symm z g) (e y)
  have hd : Function.Surjective d := affineChart_normalDerivative_surjective e he y hy g b i hg
  obtain ⟨q,hqx,hS,hf,hq,hqi⟩ := exists_affineChart_normalCoordinates e he y hy g b i hg
  let r := h.symm.toOpenPartialHomeomorph.trans e
  let Q := r.trans q
  have hH : ContMDiff 𝓘(ℂ,I A) 𝓘(ℂ,V A) ω h.symm := affineSchemePointHomeomorph_symm_analytic A
  have hH' : ContMDiff 𝓘(ℂ,V A) 𝓘(ℂ,I A) ω h := affineSchemePointHomeomorph_analytic A
  have hE : ContMDiffOn 𝓘(ℂ,V A) 𝓘(ℂ,V A) ω e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
  have hE' : ContMDiffOn 𝓘(ℂ,V A) 𝓘(ℂ,V A) ω e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
  have hR : ContMDiffOn 𝓘(ℂ,I A) 𝓘(ℂ,V A) ω r r.source :=
    hE.comp hH.contMDiffOn (fun _ hz => hz.2)
  have hR' : ContMDiffOn 𝓘(ℂ,V A) 𝓘(ℂ,I A) ω r.symm r.target := by
    change ContMDiffOn 𝓘(ℂ,V A) 𝓘(ℂ,I A) ω (h ∘ e.symm) r.target
    exact (hH'.contMDiffOn (s := Set.univ)).comp (hE'.mono (fun _ hz => hz.1)) (fun _ _ => Set.mem_univ _)
  have hQa := LogarithmicMeridian.analyticOnNhd_of_complex_biholomorphic_coordinates q.open_source hq
  have hQa' := LogarithmicMeridian.analyticOnNhd_of_complex_biholomorphic_coordinates q.open_target hqi
  have hQ : ContMDiffOn 𝓘(ℂ,V A) 𝓘(ℂ,d.ker × ℂ) ω q q.source :=
    (hQa.contDiffOn q.open_source.uniqueDiffOn).contMDiffOn
  have hQ' : ContMDiffOn 𝓘(ℂ,d.ker × ℂ) 𝓘(ℂ,V A) ω q.symm q.target :=
    (hQa'.contDiffOn q.open_target.uniqueDiffOn).contMDiffOn
  refine ⟨d,hd,Q,⟨⟨trivial,hy⟩,hqx⟩,?_,?_,?_⟩
  · intro z hz
    have hz' : h.symm z ∈ e.source := hz.1.2
    have heval : RegularFunctions.globalEvaluation (h (h.symm z)) (affineTopEquation A g) = h.symm z g :=
      (RegularFunctions.globalEvaluation_affine (.of ℂ A) (h.symm z) _).trans
        (congrArg (h.symm z) (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id g))
    change (q (e (h.symm z))).2 = _
    calc
      _ = e.symm (e (h.symm z)) g := hf _
      _ = (h.symm z) g := congrArg (fun p => p g) (e.left_inv hz')
      _ = _ := heval.symm.trans
        (congrArg (fun p => RegularFunctions.globalEvaluation p (affineTopEquation A g)) (h.apply_symm_apply z))
  · exact hQ.comp (hR.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  · exact hR'.comp (hQ'.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)

theorem exists_nativeAffinePrincipal_normalChart {ι : Type} (b : Basis ι A Ω[A⁄ℂ]) (i : ι)
    (g : A) (hg : D ℂ A g = b i) (x : M A) :
    ∃ d : V A →L[ℂ] ℂ, Function.Surjective d ∧
    ∃ Q : OpenPartialHomeomorph (M A) (d.ker × ℂ), x ∈ Q.source ∧
      (∀ y ∈ Q.source, (Q y).2 = RegularFunctions.globalEvaluation y (affineTopEquation A g)) ∧
      ContMDiffOn 𝓘(ℂ,I A) 𝓘(ℂ,d.ker × ℂ) ∞ Q Q.source ∧
      ContMDiffOn 𝓘(ℂ,d.ker × ℂ) 𝓘(ℂ,I A) ∞ Q.symm Q.target := by
  obtain ⟨d,hd,Q,hx,hg',h,h'⟩ := exists_nativeAffinePrincipal_analyticNormalChart A b i g hg x
  exact ⟨d,hd,Q,hx,hg',h.of_le le_top,h'.of_le le_top⟩

#print axioms exists_nativeAffinePrincipal_analyticNormalChart
#print axioms exists_nativeAffinePrincipal_normalChart

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
