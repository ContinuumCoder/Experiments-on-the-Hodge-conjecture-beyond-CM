import MumfordUpstream.GaussianWeierstrassMarkedResolution

/-! Smooth proper restriction over a nonempty principal open of the
original finite parameter line. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Polynomial Set TopologicalSpace
open Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianWeierstrassProjective
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.PiExponent

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev B := compactPeriodParameterLine
private abbrev Variety := OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety

/-- Generic smoothness in characteristic zero, in the form needed over the
complex projective line. -/
def GenericSmoothnessOverComplexProjectiveLine : Prop :=
  ∀ (W : Variety) (f : W.toOver ⟶ B), DenseRange f.left →
    ∀ J : B.left.Opens, (∃ x : B.left, x ∈ J) →
      ∃ U : B.left.Opens,
        U ≤ J ∧ (∃ x : B.left, x ∈ U) ∧ Smooth (f.left ∣_ U)

/-- Keep the original finite coordinate, and require that zero is deleted. -/
def gaussianPrincipalParameterOpen (g : ℂ[X]) : Spec (.of (Localization.Away g)) ⟶ B.left :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (Localization.Away g))) ≫
    finiteParameterChartOver.left

instance gaussianPrincipalParameterOpen_isOpenImmersion (g : ℂ[X]) :
    IsOpenImmersion (gaussianPrincipalParameterOpen g) := by
  let j := finiteParameterChartOver.left
  let v := Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (Localization.Away g)))
  have hj : IsOpenImmersion j := ProjectiveLine.chartMap_isOpenImmersion ℂ false
  have hv : IsOpenImmersion v := IsOpenImmersion.of_isLocalization g
  exact MorphismProperty.IsStableUnderComposition.comp_mem (P := @IsOpenImmersion) v j hv hj

theorem gaussianPrincipalParameterOpen_range (g : ℂ[X]) :
    Set.range (gaussianPrincipalParameterOpen g) =
      finiteParameterChartOver.left '' (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum ℂ[X])) := by
  let v := Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (Localization.Away g)))
  have hv : Set.range v = (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum ℂ[X])) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
  change Set.range (finiteParameterChartOver.left ∘ v) = _
  rw [Set.range_comp, hv]

/-- Restrict a dominant smooth projective model over the original
parameter line to a principal affine open. The pullback equality and the
deletion of the value zero refer to that coordinate, including when the
model is a resolution of the Weierstrass chart. -/
theorem exists_gaussianSmoothProperPrincipalRestriction
    (genericSmoothness : GenericSmoothnessOverComplexProjectiveLine)
    (W : Variety) (f : W.toOver ⟶ B) (dominant : DenseRange f.left) :
    ∃ (g : ℂ[X]) (_ : g ≠ 0) (_ : X ∣ g)
      (M : Scheme) (a : M ⟶ Spec (.of (Localization.Away g))) (b : M ⟶ W.carrier),
      IsPullback a b (gaussianPrincipalParameterOpen g) f.left ∧
      Smooth a ∧ IsProper a ∧ IsOpenImmersion b := by
  let j : Spec (.of ℂ[X]) ⟶ B.left := finiteParameterChartOver.left
  let : IsOpenImmersion j := ProjectiveLine.chartMap_isOpenImmersion ℂ false
  let x₀ : Spec (.of ℂ[X]) := affineComplexPoints.toPrimeSpectrum (Polynomial.aeval 0)
  obtain ⟨U,hUJ,⟨u,hu⟩,hSmooth⟩ :=
    genericSmoothness W f dominant j.opensRange ⟨j x₀, Set.mem_range_self x₀⟩
  obtain ⟨x,hx⟩ := hUJ hu
  have hx' : x ∈ j ⁻¹ᵁ U := by change j x ∈ U; rwa [hx]
  have hOpen : IsOpen ({x : PrimeSpectrum ℂ[X] | x ∈ j ⁻¹ᵁ U} : Set (PrimeSpectrum ℂ[X])) :=
    (j ⁻¹ᵁ U).2
  obtain ⟨_,⟨_,⟨d,rfl⟩,rfl⟩,hd,hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show x ∈ {x : PrimeSpectrum ℂ[X] | x ∈ j ⁻¹ᵁ U} from hx') hOpen
  have hd₀ : d ≠ 0 := by
    rintro rfl
    simp at hd
  let g := d * (Polynomial.X : ℂ[X])
  have hg : g ≠ 0 := mul_ne_zero hd₀ Polynomial.X_ne_zero
  have hX : (Polynomial.X : ℂ[X]) ∣ g := ⟨d,mul_comm _ _⟩
  have hRange : Set.range (gaussianPrincipalParameterOpen g) ⊆ Set.range U.ι := by
    rw [gaussianPrincipalParameterOpen_range]
    rintro _ ⟨z,hz,rfl⟩
    have hz' : z ∈ PrimeSpectrum.basicOpen d := by
      change z ∈ PrimeSpectrum.basicOpen (d * X) at hz
      rw [PrimeSpectrum.basicOpen_mul] at hz
      exact hz.1
    exact ⟨⟨j z,hsub hz'⟩,rfl⟩
  let k := IsOpenImmersion.lift U.ι (gaussianPrincipalParameterOpen g) hRange
  have hk : k ≫ U.ι = gaussianPrincipalParameterOpen g :=
    IsOpenImmersion.lift_fac _ _ _
  let M := pullback (f.left ∣_ U) k
  let a : M ⟶ Spec (.of (Localization.Away g)) := pullback.snd _ _
  let b : M ⟶ W.carrier := pullback.fst _ _ ≫ (f.left ⁻¹ᵁ U).ι
  have hCart : IsPullback a b (gaussianPrincipalParameterOpen g) f.left := by
    have h₁ : IsPullback a (pullback.fst (f.left ∣_ U) k) k (f.left ∣_ U) :=
      (IsPullback.of_hasPullback (f.left ∣_ U) k).flip
    have h₂ : IsPullback (f.left ∣_ U) (f.left ⁻¹ᵁ U).ι U.ι f.left :=
      isPullback_morphismRestrict f.left U
    simpa only [b,hk] using h₁.paste_vert h₂
  have hSep : IsSeparated B.hom := inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))
  have hComp : IsProper (f.left ≫ B.hom) := f.w.symm ▸ W.presentation.isProper
  have hProper : IsProper f.left := IsProper.of_comp f.left B.hom
  let : Smooth (f.left ∣_ U) := hSmooth
  refine ⟨g,hg,hX,M,a,b,hCart,?_,?_,?_⟩
  · dsimp only [a]
    infer_instance
  · exact MorphismProperty.of_isPullback (P := @IsProper) hCart.flip hProper
  · exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hCart inferInstance

#print axioms gaussianPrincipalParameterOpen_range
#print axioms exists_gaussianSmoothProperPrincipalRestriction

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
