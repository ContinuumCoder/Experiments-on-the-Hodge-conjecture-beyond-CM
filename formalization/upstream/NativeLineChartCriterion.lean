import MumfordUpstream.NativeEtaleMarkedLineChart
import MumfordUpstream.NativeAffineCoordinateReadout
import MumfordUpstream.RelativeSNCBoundaryGerm

/-! The affine coordinate identities of an algebraic span give the marked analytic crossing chart. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open AlgebraicGeometry CategoryTheory Filter Set TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open MumfordUpstream.GaussianWeierstrassGraphComparison
open scoped Manifold ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X T : Over complexBase} [IsIntegral X.left] [Smooth X.hom] [IsSeparated X.hom]
  {τ ι A : Type} [Fintype τ] [CommRing A] [Algebra ℂ A]
  (d : Polynomial ℂ)

abbrev scalarLineProjection (f : X ⟶ affineSchemeOver ℂ (Localization.Away d)) (x : schemeComplexPoints X) : ℂ :=
  (gaussianPrincipalParameterHomeomorph d (schemeComplexPoints.map f x)).val

def HasNativeBoundaryCharts (f : X ⟶ affineSchemeOver ℂ (Localization.Away d)) (U : X.left.Opens) : Prop :=
  ∀ x : schemeComplexPoints X, x.underlying ∉ U →
    ∃ (n : ℕ) (K : Type) (_ : NormedAddCommGroup K) (_ : NormedSpace ℝ K)
      (c : OpenPartialHomeomorph (schemeComplexPoints X) (ℂ × ((Fin n → ℂ) × K))),
      x ∈ c.source ∧
      ContMDiffAt 𝓘(ℝ,NativeModel X) 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) ∞ c x ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) 𝓘(ℝ,NativeModel X) ∞ c.symm (c x) ∧
      (∀ᶠ y in 𝓝 x, scalarLineProjection d f y = (c y).1) ∧
      (∀ᶠ y in 𝓝 x, y.underlying ∉ U ↔ ∃ i, (c y).2.1 i = 0)

private def outsidePoints (U : X.left.Opens) : Set (schemeComplexPoints X) :=
  {x | x.underlying ∉ U}

/-- The complex-point comparisons read the parameter and all marked axes
via ordinary evaluations of regular functions on the algebraic span. -/
theorem nativeNormalChart_of_affineOpenReadout
    (f : X ⟶ affineSchemeOver ℂ (Localization.Away d)) (U : X.left.Opens)
    (a : T ⟶ X) (j : T ⟶ affineSchemeOver ℂ A)
    (v : MvPolynomial (τ ⊕ Unit) ℂ →ₐ[ℂ] A) (z : schemeComplexPoints T)
    [Etale a.left] [Etale (j ≫ affineAlgHomOverSpecEquiv ℂ _ A v).left]
    (r : Localization.Away d →ₐ[ℂ] A) (hBase : a ≫ f = j ≫ affineAlgHomOverSpecEquiv ℂ _ A r)
    (hParameter : v (MvPolynomial.X (.inr ())) = r (algebraMap (Polynomial ℂ) (Localization.Away d) Polynomial.X))
    (s : Finset ι) (w : ι → A)
    (hOpen : a.left ⁻¹ᵁ U = j.left ⁻¹ᵁ PrimeSpectrum.basicOpen (∏ i ∈ s, w i))
    (axis : {i // i ∈ s ∧ nativeAffineCoordinate j (w i) z = 0} → τ)
    (hi : Function.Injective axis)
    (hAxis : ∀ i, v (MvPolynomial.X (.inl (axis i))) = w i.val) :
    ∃ (n : ℕ) (K : Type) (_ : NormedAddCommGroup K) (_ : NormedSpace ℝ K)
      (c : OpenPartialHomeomorph (schemeComplexPoints X) (ℂ × ((Fin n → ℂ) × K))),
      schemeComplexPoints.map a z ∈ c.source ∧
      ContMDiffAt 𝓘(ℝ,NativeModel X) 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) ∞ c (schemeComplexPoints.map a z) ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) 𝓘(ℝ,NativeModel X) ∞ c.symm (c (schemeComplexPoints.map a z)) ∧
      (∀ᶠ x in 𝓝 (schemeComplexPoints.map a z), scalarLineProjection d f x = (c x).1) ∧
      (∀ᶠ x in 𝓝 (schemeComplexPoints.map a z), x ∈ outsidePoints U ↔ ∃ i, (c x).2.1 i = 0) := by
  classical
  let b : T ⟶ nativePolynomialSpace (τ ⊕ Unit) := j ≫ affineAlgHomOverSpecEquiv ℂ _ A v
  let J := {i // i ∈ s ∧ nativeAffineCoordinate j (w i) z = 0}
  let injectFinite (i : J) : s := ⟨i.val,i.property.1⟩
  let : Finite J := Finite.of_injective injectFinite (fun i₁ i₂ h =>
    Subtype.ext (show i₁.val = i₂.val from congrArg (fun j : s => j.val) h))
  let : Fintype J := Fintype.ofFinite _
  let : Etale b.left := inferInstanceAs (Etale (j ≫ affineAlgHomOverSpecEquiv ℂ _ A v).left)
  have hParameter' (x : schemeComplexPoints T) :
      scalarLineProjection d f (schemeComplexPoints.map a x) =
        nativePolynomialCoordinates (τ ⊕ Unit) (schemeComplexPoints.map b x) (.inr ()) := by
    rw [scalarLineProjection, ← schemeComplexPoints.map_comp, hBase]
    rw [principalParameter_eq_readout,nativeAffineCoordinate_comp,nativePolynomialCoordinates_eq_readout]
    change nativeAffineCoordinate j (r _) x = nativeAffineCoordinate (j ≫ _) _ x
    rw [nativeAffineCoordinate_comp,hParameter]
  have hRead (x : schemeComplexPoints T) (i : J) :
      nativePolynomialCoordinates (τ ⊕ Unit) (schemeComplexPoints.map b x) (.inl (axis i)) =
        nativeAffineCoordinate j (w i.val) x := by
    rw [nativePolynomialCoordinates_eq_readout]
    change nativeAffineCoordinate (j ≫ affineAlgHomOverSpecEquiv ℂ _ A v) _ x = _
    rw [nativeAffineCoordinate_comp,hAxis]
  have hMark (x : schemeComplexPoints T) :
      schemeComplexPoints.map a x ∈ outsidePoints U ↔ (∏ i ∈ s, nativeAffineCoordinate j (w i) x) = 0 := by
    change ¬ (schemeComplexPoints.map a x).underlying ∈ U ↔ _
    have h := congrArg (fun V : T.left.Opens => x.underlying ∈ V) hOpen
    change (a.left x.underlying ∈ U) = (j.left x.underlying ∈ PrimeSpectrum.basicOpen _) at h
    change ¬ (a.left x.underlying ∈ U) ↔ _
    rw [h]
    change ¬ (schemeComplexPoints.map j x).underlying ∈ PrimeSpectrum.basicOpen _ ↔ _
    rw [nativeAffineCoordinate_underlying_mem_basicOpen (A := A) j (∏ i ∈ s, w i) x,not_not]
    change ((affineSchemePointHomeomorph A).symm (schemeComplexPoints.map j x)) (∏ i ∈ s, w i) = 0 ↔ _
    rw [map_prod]
    rfl
  have hGerm := eventually_product_eq_zero_iff_vanishingFactor s (fun i => nativeAffineCoordinate j (w i)) z
    (fun i _ => (continuous_nativeAffineCoordinate j (w i)).continuousAt)
  have hMark' : ∀ᶠ x in 𝓝 z, schemeComplexPoints.map a x ∈ outsidePoints U ↔
      ∃ i : J, nativePolynomialCoordinates (τ ⊕ Unit) (schemeComplexPoints.map b x) (.inl (axis i)) = 0 := by
    filter_upwards [hGerm] with x hx
    simp only [hRead]
    exact (hMark x).trans hx
  exact nativeNormalChart_of_etaleSpan a b z (scalarLineProjection d f) (outsidePoints U) axis hi
    (Eventually.of_forall hParameter') hMark'

#print axioms nativeNormalChart_of_affineOpenReadout

end
end MumfordUpstream.RelativeBoundaryCoordinates
