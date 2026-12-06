import MumfordUpstream.AffineRegularChartSmoothness
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.PolynomialImplicit
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Native affine-space coordinates are the evaluations of the polynomial variables. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Set
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.PolynomialEvaluation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.PolynomialImplicit
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SmoothSchemeManifold
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Manifold ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable (σ : Type) [Fintype σ]

abbrev nativePolynomialSpace := affineSchemeOver ℂ (MvPolynomial σ ℂ)
private abbrev A := CommAlgCat.of ℂ (MvPolynomial σ ℂ)
private abbrev X := nativePolynomialSpace σ

instance : IsIntegral (X σ).left := inferInstanceAs (IsIntegral (Spec (.of (MvPolynomial σ ℂ))))

instance : Smooth (X σ).hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial σ ℂ))))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)

def nativePolynomialCoordinates : schemeComplexPoints (X σ) ≃ₜ (σ → ℂ) :=
  (affineSchemePointHomeomorph (MvPolynomial σ ℂ)).symm.trans (polynomialPointHomeomorph σ)

@[simp] theorem nativePolynomialCoordinates_affinePoint (p : affineComplexPoints (MvPolynomial σ ℂ)) (i : σ) :
    nativePolynomialCoordinates σ (affineSchemePointHomeomorph _ p) i = p (MvPolynomial.X i) := by
  change polynomialPointHomeomorph σ ((affineSchemePointHomeomorph _).symm ((affineSchemePointHomeomorph _) p)) i = _
  rw [Homeomorph.symm_apply_apply,polynomialPointHomeomorph_apply]

theorem nativePolynomialCoordinates_isLocalDiffeomorph :
    IsLocalDiffeomorph 𝓘(ℂ,NativeModel (X σ)) 𝓘(ℂ,σ → ℂ) ω (nativePolynomialCoordinates σ) := by
  let e := (Fintype.equivFin σ).symm
  let L := (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : σ => ℂ) e).symm
  let c := ((polynomialPointHomeomorph σ).trans L.toHomeomorph).toOpenPartialHomeomorph
  have hC : c ∈ affineRegularAtlas (MvPolynomial σ ℂ) (Fintype.card σ) := by
    constructor
    · intro w
      exact ((contDiff_polynomial_eval w ω).comp L.symm.contDiff).contDiffOn
    · refine ⟨1,fun p _ => map_one p ▸ one_ne_zero,?_⟩
      intro i
      refine ⟨MvPolynomial.X (e i),0,?_⟩
      intro p _
      change polynomialPointHomeomorph σ p (e i) = _
      simp only [polynomialPointHomeomorph_apply,pow_zero,div_one]
  let j : affineSchemeOver ℂ (A σ) ⟶ X σ := 𝟙 _
  let d := affineChartOnScheme (A σ) j c
  have hdSource : d.source = Set.univ := by
    rw [affineChartOnScheme_source]
    change (schemeComplexPoints.affinePointMap (A σ) j) '' Set.univ = _
    rw [Set.image_univ]
    change Set.range (schemeComplexPoints.map j ∘ affineSchemePointHomeomorph (A σ)) = _
    change Set.range (schemeComplexPoints.map (𝟙 (X σ)) ∘ affineSchemePointHomeomorph (A σ)) = _
    have hId : schemeComplexPoints.map (𝟙 (X σ)) = id := funext fun x => schemeComplexPoints.map_id x
    rw [hId]
    exact (affineSchemePointHomeomorph (A σ)).surjective.range_eq
  have hdTarget : d.target = Set.univ := rfl
  have hd : ContMDiff 𝓘(ℂ,NativeModel (X σ)) 𝓘(ℂ,Fin (Fintype.card σ) → ℂ) ω d := by
    have h : ContMDiffOn 𝓘(ℂ,NativeModel (X σ)) 𝓘(ℂ,Fin (Fintype.card σ) → ℂ) ω d d.source :=
      AffineRegularChartSmoothness.affineChartOnScheme_contMDiffOn _ j c hC
    rwa [hdSource,contMDiffOn_univ] at h
  have hd' : ContMDiff 𝓘(ℂ,Fin (Fintype.card σ) → ℂ) 𝓘(ℂ,NativeModel (X σ)) ω d.symm := by
    have h : ContMDiffOn 𝓘(ℂ,Fin (Fintype.card σ) → ℂ) 𝓘(ℂ,NativeModel (X σ)) ω d.symm d.target :=
      AffineRegularChartSmoothness.affineChartOnScheme_symm_contMDiffOn _ j c hC
    rwa [hdTarget,contMDiffOn_univ] at h
  have hRead (p : affineComplexPoints (A σ)) :
      d (affineSchemePointHomeomorph (A σ) p) = L (polynomialPointHomeomorph σ p) := by
    have hp : schemeComplexPoints.affinePointMap (A σ) j p = affineSchemePointHomeomorph (A σ) p :=
      schemeComplexPoints.map_id _
    exact (congrArg d hp.symm).trans (affineChartOnScheme_apply (A σ) j c p)
  have hEq : d = L ∘ nativePolynomialCoordinates σ := by
    funext z
    obtain ⟨p,rfl⟩ := (affineSchemePointHomeomorph (A σ)).surjective z
    exact (hRead p).trans (congrArg L (congrArg (polynomialPointHomeomorph σ)
      ((affineSchemePointHomeomorph (A σ)).symm_apply_apply p).symm))
  have hEq' : d.symm = (nativePolynomialCoordinates σ).symm ∘ L.symm := by
    funext u
    apply (nativePolynomialCoordinates σ).injective
    have ht : u ∈ d.target := hdTarget ▸ trivial
    have hu : L (nativePolynomialCoordinates σ (d.symm u)) = u := by
      change (L ∘ nativePolynomialCoordinates σ) (d.symm u) = _
      rw [← hEq,d.right_inv ht]
    exact (L.injective (hu.trans (L.apply_symm_apply _).symm)).trans
      ((nativePolynomialCoordinates σ).apply_symm_apply _).symm
  let g : Diffeomorph 𝓘(ℂ,NativeModel (X σ)) 𝓘(ℂ,σ → ℂ) (schemeComplexPoints (X σ)) (σ → ℂ) ω :=
    { toEquiv := (nativePolynomialCoordinates σ).toEquiv
      contMDiff_toFun := by
        have h := L.symm.contDiff.contMDiff.comp hd
        convert h using 1
        funext z
        change nativePolynomialCoordinates σ z = L.symm (d z)
        rw [hEq,Function.comp_apply,L.symm_apply_apply]
      contMDiff_invFun := by
        have h := hd'.comp L.contDiff.contMDiff
        convert h using 1
        funext z
        change (nativePolynomialCoordinates σ).symm z = d.symm (L z)
        rw [hEq',Function.comp_apply,L.symm_apply_apply] }
  intro z
  exact ⟨g.toPartialDiffeomorph,by trivial,fun _ _ => rfl⟩

#print axioms nativePolynomialCoordinates_isLocalDiffeomorph

end
end MumfordUpstream
