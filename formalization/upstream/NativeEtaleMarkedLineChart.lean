import MumfordUpstream.NativeEtaleCoordinateSpan
import MumfordUpstream.SmoothIntegralAffinePointNeighbourhood

/-! A pointed étale span yields relative normal-crossing coordinates on the smooth total space. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open AlgebraicGeometry CategoryTheory Filter Set
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {X T : Over complexBase} [IsIntegral X.left] [Smooth X.hom] [IsSeparated X.hom]
  {τ β : Type} [Fintype τ] [Fintype β]

/-- The comparison scheme can be shrunk near its marked point. Thus the
algebraic chart need not come with an integral or affine comparison scheme. -/
theorem nativeNormalChart_of_etaleSpan (a : T ⟶ X) (b : T ⟶ nativePolynomialSpace (τ ⊕ Unit))
    [Etale a.left] [Etale b.left] (z : schemeComplexPoints T)
    (p : schemeComplexPoints X → ℂ) (Y : Set (schemeComplexPoints X))
    (axis : β → τ) (hi : Function.Injective axis)
    (hBase : ∀ᶠ t in 𝓝 z, p (schemeComplexPoints.map a t) =
      nativePolynomialCoordinates (τ ⊕ Unit) (schemeComplexPoints.map b t) (.inr ()))
    (hMark : ∀ᶠ t in 𝓝 z, schemeComplexPoints.map a t ∈ Y ↔
      ∃ j, nativePolynomialCoordinates (τ ⊕ Unit) (schemeComplexPoints.map b t) (.inl (axis j)) = 0) :
    ∃ (n : ℕ) (K : Type) (_ : NormedAddCommGroup K) (_ : NormedSpace ℝ K)
      (c : OpenPartialHomeomorph (schemeComplexPoints X) (ℂ × ((Fin n → ℂ) × K))),
      schemeComplexPoints.map a z ∈ c.source ∧
      ContMDiffAt 𝓘(ℝ,NativeModel X) 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) ∞ c (schemeComplexPoints.map a z) ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) 𝓘(ℝ,NativeModel X) ∞ c.symm (c (schemeComplexPoints.map a z)) ∧
      (∀ᶠ x in 𝓝 (schemeComplexPoints.map a z), p x = (c x).1) ∧
      (∀ᶠ x in 𝓝 (schemeComplexPoints.map a z), x ∈ Y ↔ ∃ i, (c x).2.1 i = 0) := by
  let : Smooth T.hom := a.w ▸ (inferInstance : Smooth (a.left ≫ X.hom))
  obtain ⟨W,k,w,hWA,hWI,hK,hw⟩ := exists_smoothIntegralAffinePointNeighbourhood z
  letI : IsAffine W.left := hWA
  letI : IsIntegral W.left := hWI
  letI : IsOpenImmersion k.left := hK
  letI : Smooth W.hom := k.w ▸ (inferInstance : Smooth (k.left ≫ T.hom))
  let a' := k ≫ a
  let b' := k ≫ b
  letI : Etale a'.left := inferInstanceAs (Etale (k.left ≫ a.left))
  letI : Etale b'.left := inferInstanceAs (Etale (k.left ≫ b.left))
  have h := nativeEtaleCoordinateSpan_localDiffeomorph a' b' w
  have ht : Tendsto (schemeComplexPoints.map k) (𝓝 w) (𝓝 z) := by
    have hc := (((schemeComplexPointsFunctor.map k).hom.continuous).continuousAt (x := w)).tendsto
    change Tendsto (schemeComplexPoints.map k) (𝓝 w) (𝓝 (schemeComplexPoints.map k w)) at hc
    rwa [hw] at hc
  have hBase' := ht.eventually hBase
  have hMark' := ht.eventually hMark
  simp only [← schemeComplexPoints.map_comp] at hBase' hMark'
  obtain ⟨c,hc,hC,hCi,hP,hY⟩ := normalChart_of_coordinateSpan (schemeComplexPoints.map a')
    (nativePolynomialCoordinates (τ ⊕ Unit) ∘ schemeComplexPoints.map b') w h.1 h.2 p Y axis hi hBase' hMark'
  have hx : schemeComplexPoints.map a' w = schemeComplexPoints.map a z := by
    change schemeComplexPoints.map (k ≫ a) w = _
    rw [schemeComplexPoints.map_comp,hw]
  letI : Fintype ↥((range axis)ᶜ) := Fintype.ofFinite _
  refine ⟨Fintype.card β,↥((range axis)ᶜ) → ℂ,inferInstance,inferInstance,c,?_⟩
  rw [← hx]
  exact ⟨hc,hC,hCi,hP,hY⟩

#print axioms nativeNormalChart_of_etaleSpan

end
end MumfordUpstream.RelativeBoundaryCoordinates
