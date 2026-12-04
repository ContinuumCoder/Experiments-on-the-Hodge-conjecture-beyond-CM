import MumfordUpstream.AffineRankOneExteriorSections
import MumfordUpstream.CubicProjectiveAbsoluteCharts
import MumfordUpstream.CyclicGaussianFiniteDifferentialBasis
import MumfordUpstream.CyclicPeriodGlobalDifferential
import MumfordUpstream.CyclicPeriodReciprocalDifferentialBound

/-! Every one-form section on either actual Gaussian chart has a raw
representative in that chart's Kähler differential module. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Opposite Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicGaussianAffineNormalization
open CubicProjectiveExteriorSections CubicProjectiveAbsoluteCharts
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison.FormConstants
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

attribute [local instance] OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham.sectionAlgebra

private def affineSpecCoordinateAlgEquiv (A : CommAlgCat ℂ) :
    Affine.ExteriorRestrictions.globalCoordinateAlgebra (affineComplexTest A) ≃ₐ[ℂ] A where
  __ := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  commutes' c := by
    change (Scheme.ΓSpecIso (.of A)).hom
      ((Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)) = _
    have h := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ A))) c
    change (Scheme.ΓSpecIso (.of A)).inv (algebraMap ℂ A c) =
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c) at h
    rw [← h]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of A)).inv_hom_id (algebraMap ℂ A c)

/-- A differential basis over the literal affine coordinate ring bounds
the raw exterior comparison on its open image. -/
theorem nativeExteriorSection_affineSpec_rankOne_range_surjective {A : CommAlgCat ℂ}
    {Y : Over ProjectiveSpace.complexBase} (f : affineComplexTest A ⟶ Y) [IsOpenImmersion f.left]
    (e : Ω[A⁄ℂ] ≃ₗ[A] A) :
    Function.Surjective (nativeExteriorSection Y 1 f.left.opensRange) := by
  let : IsAffine (affineComplexTest A).left := by
    change IsAffine (Spec (.of A))
    infer_instance
  let b := transportKaehlerBasis (affineSpecCoordinateAlgEquiv A)
    ((Module.Basis.singleton (Fin 1) A).map e.symm)
  rw [← Scheme.Hom.image_top_eq_opensRange]
  exact nativeExteriorSection_openAffine_rankOne_surjective f b

/-- The degree-one exterior inclusion on either of the actual period charts. -/
def periodChartOneForm (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i : Bool) :
    let X := compactPeriodOver b p hp
    let F := periodFiniteChart b p hp
    Ω[F.sectionAlgebra i⁄ℂ] →
      (Exterior.ModuleSheaf.exteriorFormsModulePresheaf X 1).obj (op (F.firstDifferentialOpen i)) := by
  dsimp only
  let F := periodFiniteChart b p hp
  change Ω[F.sectionAlgebra i⁄ℂ] → ⋀[F.sectionAlgebra i]^1 Ω[F.sectionAlgebra i⁄ℂ]
  exact fun ω => (exteriorPower.oneEquiv (F.sectionAlgebra i) Ω[F.sectionAlgebra i⁄ℂ]).symm ω

/-- A rank-one basis on the native finite chart, together with the
reciprocal basis, provides raw representatives on either chart range. -/
theorem periodChartNativeOneForm_has_kaehlerRepresentative_of_finite_coordinate
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (eFin : let A := (periodFiniteChart b p hp).algebra; Ω[A⁄ℂ] ≃ₗ[A] A) (i : Bool) :
    let X := compactPeriodOver b p hp
    let F := periodFiniteChart b p hp
    Function.Surjective (fun ω : Ω[F.sectionAlgebra i⁄ℂ] =>
      nativeExteriorSection X 1 (F.firstDifferentialOpen i)
        (periodChartOneForm b p hp i ω)) := by
  dsimp only
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let F := periodFiniteChart b p hp
  have hraw : Function.Surjective (nativeExteriorSection (compactPeriodOver b p hp) 1
      (F.firstDifferentialOpen i)) := by
    cases i
    · let : IsOpenImmersion F.inclusion.left := F.immersion
      exact nativeExteriorSection_affineSpec_rankOne_range_surjective F.inclusion eFin
    · let j := PeriodFiniteChart.reciprocalChart (b := b) (p := p) (hp := hp)
      let : IsOpenImmersion j.left := compactPeriodReciprocalOpen_isOpenImmersion b p hp
      exact nativeExteriorSection_affineSpec_rankOne_range_surjective j
        (reciprocalDifferentialCoordinate b p)
  apply hraw.comp
  intro w
  let e := exteriorPower.oneEquiv (F.sectionAlgebra i) Ω[F.sectionAlgebra i⁄ℂ]
  exact ⟨e w, e.symm_apply_apply w⟩

/-- Every native section on either actual Gaussian chart is induced by a raw
Kähler differential over the chart-range section algebra. -/
theorem gaussianChartNativeOneForm_has_kaehlerRepresentative
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i : Bool) :
    let X := compactPeriodOver .gaussian p hp
    let F := periodFiniteChart .gaussian p hp
    Function.Surjective (fun ω : Ω[F.sectionAlgebra i⁄ℂ] =>
      nativeExteriorSection X 1 (F.firstDifferentialOpen i)
        (periodChartOneForm .gaussian p hp i ω)) := by
  let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  exact periodChartNativeOneForm_has_kaehlerRepresentative_of_finite_coordinate .gaussian p hp
    (gaussianFiniteDifferentialCoordinate p hp) i

#print axioms gaussianChartNativeOneForm_has_kaehlerRepresentative

end

end MumfordUpstream.CyclicPeriodCompactCurve
