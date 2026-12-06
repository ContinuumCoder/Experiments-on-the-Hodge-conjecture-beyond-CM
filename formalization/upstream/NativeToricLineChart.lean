import MumfordUpstream.GaussianLineBoundaryCoordinates
import MumfordUpstream.NativeLineChartCriterion

/-! A toric comparison over the parameter line gives an actual analytic crossing chart. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric MumfordUpstream.RelativeBoundaryCoordinates
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {X T : Over complexBase} [IsIntegral X.left] [Smooth X.hom] [IsSeparated X.hom]
  (d : Polynomial ℂ)

private abbrev L := Localization.Away d
private abbrev P := MvPolynomial (Fin 5) (L d)
private abbrev Q (g : P d) := hypersurfaceRing g
private abbrev m (g : P d) := Ideal.Quotient.mk (Ideal.span {g})
private abbrev F (g : P d) := affineSchemeOver ℂ (Q d g)
private abbrev r (g : P d) : L d →ₐ[ℂ] Q d g := IsScalarTower.toAlgHom ℂ (L d) (Q d g)
private abbrev π (g : P d) := affineAlgHomOverSpecEquiv ℂ (L d) (Q d g) (r d g)

theorem toricNativeNormalChart_of_pointedSpan
    (f : X ⟶ affineSchemeOver ℂ (L d)) (U : X.left.Opens) (g : P d) (s : Finset (Fin 5))
    (a : T ⟶ X) (b : T ⟶ F d g) (z : schemeComplexPoints T)
    [Etale a.left] [Etale b.left]
    (hBase : a ≫ f = b ≫ π d g)
    (hOpen : a.left ⁻¹ᵁ U = b.left ⁻¹ᵁ PrimeSpectrum.basicOpen (m d g (∏ i ∈ s, MvPolynomial.X i)))
    (e : L d →+* ℂ) (y : Fin 5 → ℂ) (χ : Q d g →ₐ[ℂ] ℂ)
    (hPoint : schemeComplexPoints.map b z = affineSchemePointHomeomorph (Q d g) χ)
    (hRead : χ.toRingHom.comp (m d g) = (eval y).comp (MvPolynomial.map e))
    (hCoords : RelativeEtaleBoundaryCoordinates e y g) :
    ∃ (n : ℕ) (K : Type) (_ : NormedAddCommGroup K) (_ : NormedSpace ℝ K)
      (c : OpenPartialHomeomorph (schemeComplexPoints X) (ℂ × ((Fin n → ℂ) × K))),
      schemeComplexPoints.map a z ∈ c.source ∧
      ContMDiffAt 𝓘(ℝ,NativeModel X) 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) ∞ c (schemeComplexPoints.map a z) ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) 𝓘(ℝ,NativeModel X) ∞ c.symm (c (schemeComplexPoints.map a z)) ∧
      (∀ᶠ x in 𝓝 (schemeComplexPoints.map a z), scalarLineProjection d f x = (c x).1) ∧
      (∀ᶠ x in 𝓝 (schemeComplexPoints.map a z), x.underlying ∉ U ↔ ∃ i, (c x).2.1 i = 0) := by
  classical
  obtain ⟨n,A,hA,j,v,z₀,hJ,hV,hZ,hC,hParam,axis,hInj,hAxes⟩ :=
    exists_polynomialLineBoundaryChart d g y e χ.toRingHom hRead hCoords
  letI : CommRing A := hA
  letI : Algebra ℂ A := (j.comp (algebraMap ℂ (Q d g))).toAlgebra
  let j₀ : Q d g →ₐ[ℂ] A := ⟨j,fun _ => rfl⟩
  let v₀ : MvPolynomial (boundaryChartVariable n y ⊕ Unit) ℂ →ₐ[ℂ] A := ⟨v, hC⟩
  let ζ : A →ₐ[ℂ] ℂ := ⟨z₀,fun c => (RingHom.congr_fun hZ (algebraMap ℂ (Q d g) c)).trans (χ.commutes c)⟩
  let i := affineAlgHomOverSpecEquiv ℂ (Q d g) A j₀
  let i' := affineAlgHomOverSpecEquiv ℂ _ A v₀
  have hi : IsOpenImmersion i.left := hJ
  letI : IsOpenImmersion i.left := hi
  letI : Etale i'.left := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hV
  let W₀ := pullback b.left i.left
  let l := pullback.fst b.left i.left
  let k := pullback.snd b.left i.left
  let W := Over.mk (l ≫ T.hom)
  let L₀ : W ⟶ T := Over.homMk l rfl
  have hk : k ≫ (affineSchemeOver ℂ A).hom = W.hom := by
    rw [← i.w,← Category.assoc,← pullback.condition,Category.assoc,b.w]
    rfl
  let K₀ : W ⟶ affineSchemeOver ℂ A := Over.homMk k hk
  have hSq : L₀ ≫ b = K₀ ≫ i := Over.OverMorphism.ext pullback.condition
  let ζ₀ := affineSchemePointHomeomorph A ζ
  have hZ' : ζ.comp j₀ = χ := AlgHom.ext (RingHom.congr_fun hZ)
  have hζ : schemeComplexPoints.map i ζ₀ = schemeComplexPoints.map b z := by
    rw [hPoint]
    have h := (affineSchemePointEquiv_comap j₀ ζ).symm
    change schemeComplexPoints.map i ζ₀ = (affineSchemePointHomeomorph (Q d g) (ζ.comp j₀)) at h
    rwa [hZ'] at h
  have hT : z.left ≫ b.left = ζ₀.left ≫ i.left := congrArg Over.Hom.left hζ.symm
  let t₀ := pullback.lift z.left ζ₀.left hT
  have ht : t₀ ≫ W.hom = 𝟙 complexBase := by
    change t₀ ≫ l ≫ T.hom = 𝟙 complexBase
    rw [← Category.assoc,pullback.lift_fst]
    exact z.w
  let t : schemeComplexPoints W := Over.homMk t₀ ht
  have htL : schemeComplexPoints.map L₀ t = z := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have htK : schemeComplexPoints.map K₀ t = ζ₀ := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  let a₀ := L₀ ≫ a
  let : IsOpenImmersion L₀.left := inferInstanceAs (IsOpenImmersion l)
  let : Etale a₀.left := inferInstanceAs (Etale (L₀.left ≫ a.left))
  let : Etale K₀.left := inferInstanceAs (Etale k)
  let : Etale (K₀ ≫ i').left := inferInstanceAs (Etale (K₀.left ≫ i'.left))
  let r₀ := j₀.comp (r d g)
  have hBase₀ : a₀ ≫ f = K₀ ≫ affineAlgHomOverSpecEquiv ℂ (L d) A r₀ := by
    change (L₀ ≫ a) ≫ f = _
    rw [Category.assoc,hBase,← Category.assoc,hSq,Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom j₀.toRingHom) ≫ Spec.map (CommRingCat.ofHom (r d g).toRingHom) =
      Spec.map (CommRingCat.ofHom r₀.toRingHom)
    rw [← Spec.map_comp]
    rfl
  let w (i₀ : Fin 5) : A := j (m d g (MvPolynomial.X i₀))
  have hOpen₀ : a₀.left ⁻¹ᵁ U = K₀.left ⁻¹ᵁ PrimeSpectrum.basicOpen (∏ i₀ ∈ s, w i₀) := by
    change (L₀.left ≫ a.left) ⁻¹ᵁ U = _
    rw [Scheme.Hom.comp_preimage,hOpen,← Scheme.Hom.comp_preimage]
    have hL := congrArg Over.Hom.left hSq
    change L₀.left ≫ b.left = K₀.left ≫ i.left at hL
    rw [hL,Scheme.Hom.comp_preimage]
    change K₀.left ⁻¹ᵁ ((Spec.map (CommRingCat.ofHom j)) ⁻¹ᵁ PrimeSpectrum.basicOpen _) = _
    rw [SpecMap_preimage_basicOpen]
    simp only [CommRingCat.hom_ofHom,map_prod,w]
  have hValue (i₀ : Fin 5) : nativeAffineCoordinate K₀ (w i₀) t = y i₀ := by
    rw [nativeAffineCoordinate,htK]
    change (affineSchemePointHomeomorph A).symm (affineSchemePointHomeomorph A ζ) (w i₀) = _
    rw [Homeomorph.symm_apply_apply]
    exact (RingHom.congr_fun hZ (m d g (MvPolynomial.X i₀))).trans (by
      have h := RingHom.congr_fun hRead (MvPolynomial.X i₀)
      simpa only [RingHom.comp_apply,MvPolynomial.map_X,eval_X] using h)
  let J := {i₀ : Fin 5 // i₀ ∈ s ∧ nativeAffineCoordinate K₀ (w i₀) t = 0}
  let aJ (i₀ : J) : ↥(vanishingCoordinates y) :=
    ⟨i₀.val,(mem_vanishingCoordinates y i₀.val).mpr ((hValue i₀.val).symm ▸ i₀.property.2)⟩
  have hAJ : Function.Injective aJ := fun i j h =>
    Subtype.ext (show i.val = j.val from congrArg (fun u : ↥(vanishingCoordinates y) => u.val) h)
  have hax (i₀ : J) : v₀ (MvPolynomial.X (.inl ((axis ∘ aJ) i₀))) = w i₀.val := hAxes (aJ i₀)
  have hChart := nativeNormalChart_of_affineOpenReadout d f U a₀ K₀ v₀ t r₀ hBase₀
    hParam s w hOpen₀ (axis ∘ aJ) (hInj.comp hAJ) hax
  have hReadA : schemeComplexPoints.map a₀ t = schemeComplexPoints.map a z := by
    change schemeComplexPoints.map (L₀ ≫ a) t = _
    rw [schemeComplexPoints.map_comp,htL]
  rwa [hReadA] at hChart

#print axioms toricNativeNormalChart_of_pointedSpan

end
end MumfordUpstream.CubicAmbientTopology
