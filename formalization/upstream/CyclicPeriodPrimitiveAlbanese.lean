import MumfordUpstream.CyclicPeriodRationalPrimitiveProjector
import MumfordUpstream.WeightOneFaithfulness
import MumfordUpstream.WeightOnePolarizationPullback
import MumfordUpstream.WeightOneSplit

/-! Realization of the actual primitive cohomology as an isogeny factor of
the pointed Albanese of the compact covering curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory MonoidalCategory Module Mumford Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Albanese
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM CMAbelianVariety.CM
open scoped CategoryTheory.MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 8192

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev X := compactPeriodVariety b p hp
private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev H := compactPeriodPrimitiveHodgeStructure b p hp ζ hζ

/-- The curve polarization restricts to the literal primitive projector image. -/
def compactPeriodPrimitivePolarization : CM.Polarization.WeightOnePolarization (H b p hp ζ hζ) :=
  Mumford.Betti.weightOnePolarizationPullback _ _ (canonicalH1Polarization (X b p hp))
    (P b p hp ζ hζ).range.subtype Subtype.val_injective (compactPeriodPrimitiveHodgeInclusion b p hp ζ hζ)

/-- The group maps give an isogeny splitting; after clearing the stated
denominators, their composition on the factor is multiplication by `m * n`.
The Betti maps use the actual Albanese pullback and the original projector. -/
def HasPrimitiveAlbaneseFactor (A : AbelianVariety) (a : (X b p hp).toOver ⟶ A.toOver) : Prop :=
  ∃ (B : CMKnownResults.CM.HodgeRealization (H b p hp ζ hζ))
    (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ] (X b p hp).rationalCohomology 1)
    (f : A.toOver ⟶ B.abelianVariety.toOver) (g : B.abelianVariety.toOver ⟶ A.toOver) (m n : ℕ),
    e.toLinearMap = (schemeBettiMap (ModuleCat.of ℚ ℚ) 1 a).hom ∧
    0 < m ∧ 0 < n ∧ IsMonHom f ∧ IsMonHom g ∧
    (e.toLinearMap.comp ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f)).comp
      B.comparison.toLinearMap = (P b p hp ζ hζ).range.subtype ∧
    (B.comparison.symm.toLinearMap.comp ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g)).comp
      e.symm.toLinearMap = (P b p hp ζ hζ).rangeRestrict ∧
    g ≫ f = (𝟙 B.abelianVariety.toOver) ^ (m * n)

private theorem compose_eq_multiplication {A B : AbelianVariety}
    (f : A.toOver ⟶ B.toOver) (g : B.toOver ⟶ A.toOver) [IsMonHom f] [IsMonHom g]
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g).comp
      ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f) = LinearMap.id) :
    g ≫ f = (𝟙 B.toOver) ^ (m * n) := by
  let : IsMonHom ((𝟙 B.toOver) ^ (m * n)) :=
    MultiplicationPeriods.IntrinsicLinearMaps.nativePow_isMonHom (𝟙 B.toOver) (m * n)
  apply Mumford.h1Pullback_faithful
  rw [Mumford.h1Pullback_comp, Mumford.h1Pullback_pointwisePow, Mumford.h1Pullback_id]
  apply LinearMap.ext
  intro x
  have h' := LinearMap.congr_fun h x
  change (n : ℚ)⁻¹ • (AbelianVariety.h1Pullback g) ((m : ℚ)⁻¹ • (AbelianVariety.h1Pullback f) x) = x at h'
  rw [map_smul, smul_smul] at h'
  have hm₀ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn₀ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc : ((m : ℚ) * (n : ℚ)) * ((n : ℚ)⁻¹ * (m : ℚ)⁻¹) = 1 := by field_simp
  simpa only [Nat.cast_mul, smul_smul, hc, one_smul, LinearMap.comp_apply,
    ← Nat.cast_smul_eq_nsmul ℚ, LinearMap.smul_apply, LinearMap.id_apply] using
    congrArg (fun y : B.variety.rationalCohomology 1 => ((m * n : ℕ) : ℚ) • y) h'

/-- The primitive summand is realized by algebraic group maps on any
pointed Albanese of the original compact covering curve. -/
theorem compactPeriod_primitiveAlbaneseFactor
    (x₀ : 𝟙_ (Over Foundations.Scheme.ProjectiveSpace.complexBase) ⟶ (X b p hp).toOver)
    (A : AbelianVariety) (a : (X b p hp).toOver ⟶ A.toOver) (ha : IsAlbaneseMap (X b p hp) x₀ A a) :
    HasPrimitiveAlbaneseFactor b p hp ζ hζ A a := by
  let X := X b p hp
  let P := P b p hp ζ hζ
  let H := H b p hp ζ hζ
  let i := P.range.subtype
  let r := P.rangeRestrict
  obtain ⟨HA, HX, e, hA, hX, hEq, he, hs⟩ := albanese_h1_hodge_iso X x₀ A a ha
  let iA := e.symm.toLinearMap.comp i
  let rA := r.comp e.toLinearMap
  have hsplit : rA.comp iA = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change r (e (e.symm (i x))) = x
    rw [e.apply_symm_apply]
    exact LinearMap.congr_fun (compactPeriodRationalPrimitiveProjector_retract b p hp ζ hζ) x
  have hA₁ : HA.holomorphic = A.h1Holomorphic := hA.1
  have hA₂ : HA.antiholomorphic = A.h1Antiholomorphic := hA.2
  have hX₁ : HX.holomorphic = (canonicalH1 X).holomorphic := hX.1
  have hX₂ : HX.antiholomorphic = (canonicalH1 X).antiholomorphic := hX.2
  have hI : IsHodgeMap H (canonicalH1 X) i := compactPeriodPrimitiveHodgeInclusion b p hp ζ hζ
  have hR : IsHodgeMap (canonicalH1 X) H r := compactPeriodPrimitiveHodgeRetraction b p hp ζ hζ
  have hi₁ : ∀ x ∈ H.holomorphic, iA.baseChange ℂ x ∈ A.h1Holomorphic := by
    intro x hx
    rw [← hA₁, LinearMap.baseChange_comp, LinearMap.comp_apply]
    apply hs
    rw [hX₁]
    exact hI x hx
  have hi₂ : ∀ x ∈ H.antiholomorphic, iA.baseChange ℂ x ∈ A.h1Antiholomorphic := by
    intro x hx
    rw [← hA₂, LinearMap.baseChange_comp, LinearMap.comp_apply]
    apply hs.map_antiholomorphic
    rw [hX₂]
    exact hI.map_antiholomorphic hx
  have hr₁ : ∀ x ∈ A.h1Holomorphic, rA.baseChange ℂ x ∈ H.holomorphic := by
    intro x hx
    rw [← hA₁] at hx
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
    apply hR
    rw [← hX₁]
    exact he x hx
  have hr₂ : ∀ x ∈ A.h1Antiholomorphic, rA.baseChange ℂ x ∈ H.antiholomorphic := by
    intro x hx
    rw [← hA₂] at hx
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
    apply hR.map_antiholomorphic
    rw [← hX₂]
    exact he.map_antiholomorphic hx
  obtain ⟨B,f,g,m,n,hm,hn,hf,hg,hi,hr,hcomp⟩ := splitWeightOneRealization A H
    (compactPeriodPrimitivePolarization b p hp ζ hζ) iA rA hsplit hi₁ hi₂ hr₁ hr₂
  let := hf
  let := hg
  refine ⟨B,e,f,g,m,n,hEq,hm,hn,hf,hg,?_,?_,compose_eq_multiplication f g m n hm hn hcomp⟩
  · apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun hi x
    change ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f) (B.comparison x) = e.symm (i x) at h
    change e (((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f) (B.comparison x)) = i x
    rw [h, e.apply_symm_apply]
  · apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun hr (e.symm x)
    change B.comparison.symm (((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g) (e.symm x)) = r (e (e.symm x)) at h
    rw [e.apply_symm_apply] at h
    exact h

#print axioms compactPeriodPrimitivePolarization
#print axioms compactPeriod_primitiveAlbaneseFactor

theorem exists_compactPeriod_primitiveAlbaneseFactor
    (x₀ : 𝟙_ (Over Foundations.Scheme.ProjectiveSpace.complexBase) ⟶ (X b p hp).toOver) :
    ∃ (A : AbelianVariety) (a : (X b p hp).toOver ⟶ A.toOver),
      IsAlbaneseMap (X b p hp) x₀ A a ∧ HasPrimitiveAlbaneseFactor b p hp ζ hζ A a := by
  obtain ⟨A,a,ha⟩ := Albanese.Construction.Mon.exists_albanese (X b p hp).presentation x₀
  have hAlb : IsAlbaneseMap (X b p hp) x₀ A a := by simpa only [IsAlbaneseMap, MonObj.one_eq_one] using ha
  exact ⟨A,a,hAlb,compactPeriod_primitiveAlbaneseFactor b p hp ζ hζ x₀ A a hAlb⟩

#print axioms exists_compactPeriod_primitiveAlbaneseFactor

end

end MumfordUpstream.CyclicPeriodCompactCurve
