import MumfordUpstream.NativeToricLineChart
import MumfordUpstream.AffineHypersurfaceBaseChange
import MumfordUpstream.PointedEtaleSpanBaseChange
import MumfordUpstream.RelativeToricBoundaryBaseChange

/-! Restricting the pointed toric pair to the branch line gives its analytic normal chart. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Set MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric MumfordUpstream.RelativeBoundaryCoordinates
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {R : Type} [CommRing R] [Algebra ℂ R] (d : Polynomial ℂ)
private abbrev L := Localization.Away d
private abbrev sp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)
private abbrev m {A : Type} [CommRing A] (g : MvPolynomial (Fin 5) A) := Ideal.Quotient.mk (Ideal.span {g})

/-- The actual relative scheme restricted to the affine parameter line. -/
abbrev relativeLineFamily {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) (a : R →ₐ[ℂ] L d) : Over complexBase :=
  Over.mk (pullback.snd f (sp a.toRingHom) ≫ (affineSchemeOver ℂ (L d)).hom)

abbrev relativeLineFamilyProjection {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) (a : R →ₐ[ℂ] L d) :
    relativeLineFamily d f a ⟶ affineSchemeOver ℂ (L d) := Over.homMk (pullback.snd f (sp a.toRingHom)) rfl

theorem toricNativeNormalChart_of_coefficientSpan {X T : Scheme.{0}} (f : X ⟶ Spec (.of R))
    (α : R →ₐ[ℂ] L d) (U : X.Opens)
    [IsIntegral (relativeLineFamily d f α).left] [Smooth (relativeLineFamily d f α).hom]
    [IsSeparated (relativeLineFamily d f α).hom]
    (g : MvPolynomial (Fin 5) R) (s : Finset (Fin 5)) (a : T ⟶ X)
    (b : T ⟶ Spec (.of (hypersurfaceRing g))) [Etale a] [Etale b]
    (hBase : a ≫ f = b ≫ relativeHypersurfaceStructure g)
    (hOpen : a ⁻¹ᵁ U = b ⁻¹ᵁ PrimeSpectrum.basicOpen (m g (∏ i ∈ s, MvPolynomial.X i)))
    (x : schemeComplexPoints (relativeLineFamily d f α)) (z : Spec (.of ℂ) ⟶ T)
    (hz : z ≫ a = x.left ≫ pullback.fst f (sp α.toRingHom))
    (e : L d →ₐ[ℂ] ℂ) (hx : x.left ≫ pullback.snd f (sp α.toRingHom) = sp e.toRingHom)
    (y : Fin 5 → ℂ) (χ : hypersurfaceRing g →+* ℂ) (hZ : z ≫ b = sp χ)
    (hRead : χ.comp (m g) = (eval y).comp (MvPolynomial.map (e.toRingHom.comp α.toRingHom)))
    (hCoords : RelativeEtaleBoundaryCoordinates (e.toRingHom.comp α.toRingHom) y g) :
    let V := pullback.fst f (sp α.toRingHom) ⁻¹ᵁ U
    let p := relativeLineFamilyProjection d f α
    ∃ (n : ℕ) (K : Type) (_ : NormedAddCommGroup K) (_ : NormedSpace ℝ K)
      (c : OpenPartialHomeomorph (schemeComplexPoints (relativeLineFamily d f α)) (ℂ × ((Fin n → ℂ) × K))),
      x ∈ c.source ∧
      ContMDiffAt 𝓘(ℝ,NativeModel (relativeLineFamily d f α)) 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) ∞ c x ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) 𝓘(ℝ,NativeModel (relativeLineFamily d f α)) ∞ c.symm (c x) ∧
      (∀ᶠ w in 𝓝 x, scalarLineProjection d p w = (c w).1) ∧
      (∀ᶠ w in 𝓝 x, w.underlying ∉ V ↔ ∃ i, (c w).2.1 i = 0) := by
  let G := g.map α.toRingHom
  let q := hypersurfaceCoefficientMap α.toRingHom g
  let p := relativeLineFamilyProjection d f α
  obtain ⟨W,a',b',t,ha,hb,ht,htZ,hAB,hOpen'⟩ := exists_pointedEtaleSpan_baseChange f
    (relativeHypersurfaceStructure g) (sp α.toRingHom) a b hBase (sp q) (relativeHypersurfaceStructure G)
    (hypersurfaceCoefficientMap_isPullback α.toRingHom g) x.left z hz U _ hOpen
  have hGOpen : (sp q) ⁻¹ᵁ PrimeSpectrum.basicOpen (m g (∏ i ∈ s, MvPolynomial.X i)) =
      PrimeSpectrum.basicOpen (m G (∏ i ∈ s, MvPolynomial.X i)) := by
    rw [hypersurfaceCoefficientMap_preimage_basicOpen]
    simp only [map_prod,MvPolynomial.map_X]
    rfl
  rw [hGOpen] at hOpen'
  let W' := Over.mk (a' ≫ (relativeLineFamily d f α).hom)
  let au : W' ⟶ relativeLineFamily d f α := Over.homMk a' rfl
  have hbW : b' ≫ (affineSchemeOver ℂ (hypersurfaceRing G)).hom = W'.hom := by
    change b' ≫ (affineSchemeOver ℂ (hypersurfaceRing G)).hom =
      a' ≫ pullback.snd f (sp α.toRingHom) ≫ (affineSchemeOver ℂ (L d)).hom
    rw [← Category.assoc, hAB, Category.assoc]
    congr 1
    change sp (algebraMap ℂ (hypersurfaceRing G)) = relativeHypersurfaceStructure G ≫ sp (algebraMap ℂ (L d))
    rw [relativeHypersurfaceStructure,← Spec.map_comp,← CommRingCat.ofHom_comp,← IsScalarTower.algebraMap_eq]
  let bu : W' ⟶ affineSchemeOver ℂ (hypersurfaceRing G) := Over.homMk b' hbW
  have htW : t ≫ W'.hom = 𝟙 complexBase := by
    change t ≫ a' ≫ (relativeLineFamily d f α).hom = _
    rw [← Category.assoc,ht]
    exact x.w
  let tu : schemeComplexPoints W' := Over.homMk t htW
  have htu : schemeComplexPoints.map au tu = x := Over.OverMorphism.ext ht
  have htuB : (t ≫ b') ≫ relativeHypersurfaceStructure G = sp e.toRingHom := by
    rw [Category.assoc,← hAB,← Category.assoc,ht,hx]
  obtain ⟨χ₀,hχ₀⟩ := Spec.map_surjective (t ≫ b')
  have hχ : χ₀.hom.comp q = χ := by
    rw [hZ,← hχ₀,← Spec.map_comp] at htZ
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective htZ)
  have he : χ₀.hom.comp (algebraMap (L d) (hypersurfaceRing G)) = e.toRingHom := by
    rw [relativeHypersurfaceStructure,← hχ₀,← Spec.map_comp] at htuB
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective htuB)
  have hc (c : ℂ) : χ₀.hom (algebraMap ℂ (hypersurfaceRing G) c) = c := by
    rw [IsScalarTower.algebraMap_apply ℂ (L d) (hypersurfaceRing G)]
    exact (RingHom.congr_fun he _).trans (e.commutes c)
  let χAlg : hypersurfaceRing G →ₐ[ℂ] ℂ := ⟨χ₀.hom,hc⟩
  have hpt : schemeComplexPoints.map bu tu = affineSchemePointHomeomorph (hypersurfaceRing G) χAlg := by
    apply Over.OverMorphism.ext
    change t ≫ b' = (affineComplexPointsOverEquiv (hypersurfaceRing G) χAlg).left
    rw [affineComplexPointsOverEquiv_left]
    exact hχ₀.symm
  have hBase' : au ≫ p = bu ≫ affineAlgHomOverSpecEquiv ℂ (L d) (hypersurfaceRing G)
      (IsScalarTower.toAlgHom ℂ (L d) (hypersurfaceRing G)) := Over.OverMorphism.ext hAB
  let : Etale au.left := ha
  let : Etale bu.left := hb
  have h := toricNativeNormalChart_of_pointedSpan d p _ G s au bu tu hBase' hOpen' e.toRingHom y χAlg hpt
    (hypersurfaceCoefficientMap_character α.toRingHom g e.toRingHom y χ χ₀.hom hRead hχ he)
    (relativeEtaleBoundaryCoordinates_map α.toRingHom e.toRingHom y g hCoords)
  rwa [htu] at h

#print axioms toricNativeNormalChart_of_coefficientSpan

end
end MumfordUpstream.CubicAmbientTopology
