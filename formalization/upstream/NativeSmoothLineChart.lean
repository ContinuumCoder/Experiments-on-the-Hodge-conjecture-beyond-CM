import MumfordUpstream.NativeLineChartCriterion
import MumfordUpstream.SmoothAffineLineCoordinates
import OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction

/-! The regular part of a smooth relative family has the empty boundary chart. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open AlgebraicGeometry CategoryTheory Filter Set MvPolynomial
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open scoped Manifold ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom] [IsSeparated X.hom]
  {A : Type} [CommRing A] [Algebra ℂ A] (d : Polynomial ℂ)

theorem nativeNormalChart_of_smoothAffineOpen
    (f : X ⟶ affineSchemeOver ℂ (Localization.Away d)) [Smooth f.left] (U : X.left.Opens)
    (j : affineSchemeOver ℂ A ⟶ X) [IsOpenImmersion j.left]
    (hU : j.left ⁻¹ᵁ U = ⊤) (z : affineComplexPoints A) :
    let x := schemeComplexPoints.map j (affineSchemePointHomeomorph A z)
    ∃ (n : ℕ) (K : Type) (_ : NormedAddCommGroup K) (_ : NormedSpace ℝ K)
      (c : OpenPartialHomeomorph (schemeComplexPoints X) (ℂ × ((Fin n → ℂ) × K))),
      x ∈ c.source ∧
      ContMDiffAt 𝓘(ℝ,NativeModel X) 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) ∞ c x ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) 𝓘(ℝ,NativeModel X) ∞ c.symm (c x) ∧
      (∀ᶠ y in 𝓝 x, scalarLineProjection d f y = (c y).1) ∧
      (∀ᶠ y in 𝓝 x, y.underlying ∉ U ↔ ∃ i, (c y).2.1 i = 0) := by
  let L := Localization.Away d
  let H := affineAlgHomOverSpecEquiv ℂ L A
  let r := H.symm (j ≫ f)
  have hr : H r = j ≫ f := H.apply_symm_apply _
  let : Algebra L A := r.toRingHom.toAlgebra
  let : IsScalarTower ℂ L A := IsScalarTower.of_algebraMap_eq (fun c => (r.commutes c).symm)
  let : Algebra.Smooth L A := by
    have hs : Smooth (H r).left := hr.symm ▸ (inferInstance : Smooth (j.left ≫ f.left))
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap L A))) at hs
    exact (RingHom.smooth_algebraMap).mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  obtain ⟨g,hg,n,v,hEt,hC,hParameter⟩ := exists_smoothAffineLineCoordinates d z.toRingHom
  let B := Localization.Away g
  let ρ := IsScalarTower.toAlgHom ℂ A B
  let q : affineSchemeOver ℂ B ⟶ affineSchemeOver ℂ A := affineAlgHomOverSpecEquiv ℂ A B ρ
  let j₀ : affineSchemeOver ℂ B ⟶ X := q ≫ j
  let j₁ : affineSchemeOver ℂ B ⟶ affineSchemeOver ℂ B := 𝟙 _
  let : IsOpenImmersion q.left := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    exact IsOpenImmersion.of_isLocalization g
  let : Etale j₀.left := inferInstanceAs (Etale (q.left ≫ j.left))
  let v₀ : MvPolynomial (Fin n ⊕ Unit) ℂ →ₐ[ℂ] B :=
    ⟨v,fun c => (hC c).trans (congrArg (algebraMap A B) (r.commutes c))⟩
  let : Etale (j₁ ≫ affineAlgHomOverSpecEquiv ℂ _ B v₀).left := by
    change Etale (𝟙 _ ≫ Spec.map (CommRingCat.ofHom v))
    rw [Category.id_comp]
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hEt
  have hζU : IsUnit (z.toRingHom g) := isUnit_iff_ne_zero.mpr hg
  let ζ₀ : B →+* ℂ := IsLocalization.Away.lift (S := B) (g := z.toRingHom) g hζU
  let ζ : B →ₐ[ℂ] ℂ := ⟨ζ₀,fun c =>
    (congrArg ζ₀ (ρ.commutes c).symm).trans ((IsLocalization.Away.lift_eq g hζU _).trans (z.commutes c))⟩
  let t := affineSchemePointHomeomorph B ζ
  have ht : schemeComplexPoints.map q t = affineSchemePointHomeomorph A z := by
    have h := (affineSchemePointEquiv_comap ρ ζ).symm
    have hz : ζ.comp ρ = z := by
      apply AlgHom.ext
      intro c
      change ζ₀ (algebraMap A B c) = z.toRingHom c
      exact IsLocalization.Away.lift_eq g hζU c
    change schemeComplexPoints.map q t = affineSchemePointHomeomorph A (ζ.comp ρ) at h
    rwa [hz] at h
  let r₀ := ρ.comp r
  have hf : j₀ ≫ f = j₁ ≫ affineAlgHomOverSpecEquiv ℂ L B r₀ := by
    change (q ≫ j) ≫ f = 𝟙 (affineSchemeOver ℂ B) ≫ affineAlgHomOverSpecEquiv ℂ L B r₀
    rw [Category.assoc,← hr,Category.id_comp]
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ Spec.map (CommRingCat.ofHom r.toRingHom) =
      Spec.map (CommRingCat.ofHom r₀.toRingHom)
    rw [← Spec.map_comp]
    rfl
  have hW : j₀.left ⁻¹ᵁ U = j₁.left ⁻¹ᵁ PrimeSpectrum.basicOpen (∏ i ∈ (∅ : Finset Empty), (1 : B)) := by
    change (q.left ≫ j.left) ⁻¹ᵁ U = _
    rw [Scheme.Hom.comp_preimage,hU,Scheme.Hom.preimage_top,Finset.prod_empty,PrimeSpectrum.basicOpen_one,
      Scheme.Hom.preimage_top]
  let axis : {i : Empty // i ∈ (∅ : Finset Empty) ∧ nativeAffineCoordinate j₁ (1 : B) t = 0} → Fin n :=
    fun i => i.val.elim
  have h := nativeNormalChart_of_affineOpenReadout d f U j₀ j₁ v₀ t r₀ hf hParameter
    (∅ : Finset Empty) (fun _ => (1 : B)) hW axis (fun i _ _ => i.val.elim) (fun i => i.val.elim)
  have hT : schemeComplexPoints.map j₀ t = schemeComplexPoints.map j (affineSchemePointHomeomorph A z) := by
    change schemeComplexPoints.map (q ≫ j) t = _
    rw [schemeComplexPoints.map_comp,ht]
  rwa [hT] at h

#print axioms nativeNormalChart_of_smoothAffineOpen

omit [CommRing A] [Algebra ℂ A] in
theorem nativeNormalChart_of_smoothInterior
    (f : X ⟶ affineSchemeOver ℂ (Localization.Away d)) [Smooth f.left] (U : X.left.Opens)
    (x : schemeComplexPoints X) (hx : x.underlying ∈ U) :
    ∃ (n : ℕ) (K : Type) (_ : NormedAddCommGroup K) (_ : NormedSpace ℝ K)
      (c : OpenPartialHomeomorph (schemeComplexPoints X) (ℂ × ((Fin n → ℂ) × K))),
      x ∈ c.source ∧
      ContMDiffAt 𝓘(ℝ,NativeModel X) 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) ∞ c x ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) 𝓘(ℝ,NativeModel X) ∞ c.symm (c x) ∧
      (∀ᶠ y in 𝓝 x, scalarLineProjection d f y = (c y).1) ∧
      (∀ᶠ y in 𝓝 x, y.underlying ∉ U ↔ ∃ i, (c y).2.1 i = 0) := by
  let Z := openSchemeOver X U
  let j := openSchemeInclusion X U
  let e := openSchemePointHomeomorph X U
  let y := e.symm ⟨x,hx⟩
  have hy : schemeComplexPoints.map j y = x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  obtain ⟨V,hV,z,hz⟩ := schemeComplexPoints.exists_affineOpenPoint_lift Z y
  let a := schemeComplexPoints.affineOpenSchemeMap Z V hV
  let b := a ≫ j
  let : IsOpenImmersion a.left := inferInstanceAs (IsOpenImmersion hV.fromSpec)
  let : IsOpenImmersion b.left := inferInstanceAs (IsOpenImmersion (a.left ≫ j.left))
  have hb : b.left ⁻¹ᵁ U = ⊤ := by
    change (a.left ≫ U.ι) ⁻¹ᵁ U = _
    rw [Scheme.Hom.comp_preimage]
    have ht : U.ι ⁻¹ᵁ U = ⊤ := by
      apply top_unique
      intro v _
      exact v.property
    rw [ht,Scheme.Hom.preimage_top]
  have h := nativeNormalChart_of_smoothAffineOpen d f U b hb z
  have hpt : schemeComplexPoints.map b (affineSchemePointHomeomorph _ z) = x := by
    change schemeComplexPoints.map (a ≫ j) (affineSchemePointHomeomorph _ z) = _
    rw [schemeComplexPoints.map_comp]
    exact (congrArg (schemeComplexPoints.map j) hz).trans hy
  rwa [hpt] at h

#print axioms nativeNormalChart_of_smoothInterior

end
end MumfordUpstream.RelativeBoundaryCoordinates
