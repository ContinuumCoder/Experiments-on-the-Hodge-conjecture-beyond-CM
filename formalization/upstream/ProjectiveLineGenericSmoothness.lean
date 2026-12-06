import MumfordUpstream.PolynomialCoordinateSmoothness
import MumfordUpstream.GaussianWeierstrassParameterDominance
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Generic smoothness on a base with a dense polynomial coordinate chart. -/

namespace MumfordUpstream.GenericSmoothLine

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Polynomial

universe u

noncomputable section

local instance affineLocallyOfFinitePresentation
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.FinitePresentation R A] :
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  (LocallyOfFinitePresentation.SpecMap_iff _).mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)

/-- Smoothness at an affine prime yields membership in the native
scheme-theoretic smooth locus. -/
theorem affine_mem_smoothLocus_of_isSmoothAt
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A]
    (p : PrimeSpectrum A) [Algebra.IsSmoothAt R p.asIdeal] :
    (p : Spec (.of A)) ∈ (Spec.map (CommRingCat.ofHom (algebraMap R A))).smoothLocus := by
  obtain ⟨s, hs, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R p.asIdeal
  let L := Localization.Away s
  let := hsm
  let v := Spec.map (CommRingCat.ofHom (algebraMap A L))
  let : IsOpenImmersion v := IsOpenImmersion.of_isLocalization s
  let f := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have h : Smooth (v ≫ f) := by
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)))
    rw [← Spec.map_comp]
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    change RingHom.Smooth ((algebraMap A L).comp (algebraMap R A))
    rw [← IsScalarTower.algebraMap_eq R A L]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have hpr : p ∈ (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A)) := hs
  rw [← PrimeSpectrum.localization_away_comap_range L s] at hpr
  obtain ⟨q, hq⟩ := hpr
  have hq' : v q = (p : Spec (.of A)) := hq
  have hqsm : (q : Spec (.of L)) ∈ v ⁻¹ᵁ f.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
    trivial
  change v q ∈ f.smoothLocus at hqsm
  rwa [hq'] at hqsm

abbrev polynomialLineToField (k : Type u) [CommRing k] :
    Spec (.of k[X]) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X]))

/-- A scheme smooth over the ground field is relatively smooth at
every point above the generic point of a polynomial coordinate. -/
theorem generic_fibre_mem_smoothLocus_of_smooth_over_field
    (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k[X]))
    [LocallyOfFinitePresentation f] [Smooth (f ≫ polynomialLineToField k)]
    (x : X) (hx : f x = (⊥ : PrimeSpectrum k[X])) : x ∈ f.smoothLocus := by
  let V := X.affineOpenCover
  let i := V.idx x
  obtain ⟨y, hy⟩ := V.covers x
  let A := V.X i
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (V.f i ≫ f)
  let : Algebra k[X] A := φ.hom.toAlgebra
  let : Algebra k A := (φ.hom.comp (Polynomial.C : k →+* k[X])).toAlgebra
  let : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq' rfl
  have hfp : LocallyOfFinitePresentation (Spec.map φ) := by
    rw [hφ]
    infer_instance
  let : Algebra.FinitePresentation k[X] A :=
    RingHom.finitePresentation_algebraMap.mp ((LocallyOfFinitePresentation.SpecMap_iff _).mp hfp)
  have hs : Smooth (Spec.map φ ≫ polynomialLineToField k) := by
    rw [hφ, Category.assoc]
    infer_instance
  let ψ : CommRingCat.of k ⟶ A :=
    CommRingCat.ofHom (φ.hom.comp (Polynomial.C : k →+* k[X]))
  have hψ : Smooth (Spec.map ψ) := by
    rw [show ψ = CommRingCat.ofHom (Polynomial.C : k →+* k[X]) ≫ φ from rfl, Spec.map_comp]
    exact hs
  let : Algebra.Smooth k A :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hψ)
  let p : PrimeSpectrum A := y
  have hp : Ideal.comap (algebraMap k[X] A) p.asIdeal = ⊥ := by
    have heq : PrimeSpectrum.comap φ.hom p = (⊥ : PrimeSpectrum k[X]) := by
      change (Spec.map φ) y = (⊥ : PrimeSpectrum k[X])
      rw [hφ]
      change f (V.f i y) = _
      rw [hy, hx]
    exact congrArg PrimeSpectrum.asIdeal heq
  let : Algebra.IsSmoothAt k[X] p.asIdeal := polynomial_isSmoothAt_of_generic k A p hp
  have hSmooth : y ∈ (V.f i ≫ f).smoothLocus := by
    have h := affine_mem_smoothLocus_of_isSmoothAt k[X] A p
    change y ∈ (Spec.map φ).smoothLocus at h
    simpa only [hφ] using h
  have hPre : y ∈ (V.f i) ⁻¹ᵁ f.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq]
    exact hSmooth
  change V.f i y ∈ f.smoothLocus at hPre
  rwa [hy] at hPre

/-- If the entire fibre over a point is in the smooth locus, a proper
morphism restricts to a smooth morphism over some neighborhood of that point. -/
theorem proper_smooth_restrict_at {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [LocallyOfFinitePresentation f] {s : Y}
    (hs : ∀ x : X, f x = s → x ∈ f.smoothLocus)
    (J : Y.Opens) (hJ : s ∈ J) :
    ∃ U : Y.Opens, U ≤ J ∧ s ∈ U ∧ Smooth (f ∣_ U) := by
  let Z : Set Y := f '' (f.smoothLocus : Set X)ᶜ
  have hZ : IsClosed Z := f.isClosedMap _ f.smoothLocus.isOpen.isClosed_compl
  have hsZ : s ∉ Z := by
    rintro ⟨x, hx, heq⟩
    exact hx (hs x heq)
  let U : Y.Opens := J ⊓ ⟨Zᶜ, hZ.isOpen_compl⟩
  have hpre : f ⁻¹ᵁ U ≤ f.smoothLocus := by
    intro x hx
    by_contra hn
    have hx' : f x ∉ Z := hx.2
    exact hx' ⟨x, hn, rfl⟩
  have hSmooth : Smooth ((f ∣_ U) ≫ U.ι) := by
    rw [morphismRestrict_ι]
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique (fun x _ => hpre x.property)
  have hpb : IsPullback (𝟙 (f ⁻¹ᵁ U).toScheme) (f ∣_ U)
      ((f ∣_ U) ≫ U.ι) U.ι :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  exact ⟨U, inf_le_left, ⟨hJ, hsZ⟩, MorphismProperty.of_isPullback hpb hSmooth⟩

/-- A proper morphism from a smooth scheme to a base with a dense
polynomial chart is smooth over a nonempty open inside any given
nonempty open of the base. -/
theorem proper_smooth_open_inside_of_dense_polynomial_chart
    (k : Type u) [Field k] [CharZero k] {X Y : Scheme.{u}}
    {h : Y ⟶ Spec (.of k)} (f : X ⟶ Y)
    [IsProper f] [LocallyOfFinitePresentation f] [Smooth (f ≫ h)]
    (j : Spec (.of k[X]) ⟶ Y) [IsOpenImmersion j]
    (hj : DenseRange j) (hjh : j ≫ h = polynomialLineToField k)
    (J : Y.Opens) (hJ : ∃ x : Y, x ∈ J) :
    ∃ U : Y.Opens, U ≤ J ∧ (∃ x : Y, x ∈ U) ∧ Smooth (f ∣_ U) := by
  let η : Spec (.of k[X]) := (⊥ : PrimeSpectrum k[X])
  have hd : Dense (Set.range j) := hj
  obtain ⟨y,hy,⟨w,hw⟩⟩ := hd.inter_open_nonempty (J : Set Y) J.isOpen hJ
  have hη : IsGenericPoint η Set.univ := by
    change IsGenericPoint (⊥ : PrimeSpectrum k[X]) Set.univ
    rw [← genericPoint_eq_bot_of_affine (CommRingCat.of k[X])]
    exact genericPoint_spec _
  have hjη : j η ∈ J := by
    change η ∈ j ⁻¹ᵁ J
    apply (hη.mem_open_set_iff (j ⁻¹ᵁ J).isOpen).mpr
    refine ⟨w, Set.mem_univ _, ?_⟩
    change j w ∈ J
    rwa [hw]
  let a := pullback.fst f j
  let b := pullback.snd f j
  let : Smooth (b ≫ polynomialLineToField k) := by
    change Smooth (pullback.snd f j ≫ polynomialLineToField k)
    rw [← hjh, ← Category.assoc, ← pullback.condition, Category.assoc]
    infer_instance
  have hs (x : X) (hx : f x = j η) : x ∈ f.smoothLocus := by
    have hr : x ∈ Set.range a := by
      change x ∈ Set.range (pullback.fst f j)
      rw [Scheme.Pullback.range_fst]
      exact ⟨η, hx.symm⟩
    obtain ⟨v,hv⟩ := hr
    have hc : f (a v) = j (b v) := by
      change (pullback.fst f j ≫ f) v = (pullback.snd f j ≫ j) v
      rw [pullback.condition]
    have hb : b v = η := j.isOpenEmbedding.injective
      (hc.symm.trans ((congrArg f hv).trans hx))
    have hm := generic_fibre_mem_smoothLocus_of_smooth_over_field k b v hb
    have hjm : b v ∈ j.smoothLocus := by
      rw [Scheme.Hom.smoothLocus_eq_top]
      trivial
    have hcomp : v ∈ (b ≫ j).smoothLocus := by
      rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp]
      change ((b.stalkMap v).hom.comp (j.stalkMap (b v)).hom).FormallySmooth
      exact (Scheme.Hom.mem_smoothLocus.mp hjm).comp (Scheme.Hom.mem_smoothLocus.mp hm)
    have ha : v ∈ a ⁻¹ᵁ f.smoothLocus := by
      change v ∈ (pullback.fst f j) ⁻¹ᵁ f.smoothLocus
      rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.mem_smoothLocus, pullback.condition]
      exact Scheme.Hom.mem_smoothLocus.mp hcomp
    change a v ∈ f.smoothLocus at ha
    rwa [hv] at ha
  obtain ⟨U,hUJ,hu,hsm⟩ := proper_smooth_restrict_at f hs J hjη
  exact ⟨U,hUJ,⟨j η,hu⟩,hsm⟩

end

end MumfordUpstream.GenericSmoothLine

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.PiExponent OAI.PiExponentSeshadri.Projective

noncomputable section

private abbrev B := compactPeriodParameterLine
private abbrev Variety := OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety

/-- Generic smoothness for the precise projective parameter line and
the actual integral smooth projective models used in the Mumford proof. -/
theorem genericSmoothnessOverComplexProjectiveLine
    (W : Variety) (f : W.toOver ⟶ B) (_ : DenseRange f.left)
    (J : B.left.Opens) (hJ : ∃ x : B.left, x ∈ J) :
    ∃ U : B.left.Opens, U ≤ J ∧ (∃ x : B.left, x ∈ U) ∧ Smooth (f.left ∣_ U) := by
  let : IsProper B.hom := ProjectiveLine.structureMap_isProper ℂ
  let : IsSeparated B.hom := inferInstance
  let : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have hf : IsProper (f.left ≫ B.hom) := f.w.symm ▸ W.presentation.isProper
  let : IsProper f.left := IsProper.of_comp f.left B.hom
  let : Smooth (f.left ≫ B.hom) := f.w.symm ▸ W.presentation.smooth
  have hj : IsOpenImmersion finiteParameterChartOver.left := ProjectiveLine.chartMap_isOpenImmersion ℂ false
  exact @GenericSmoothLine.proper_smooth_open_inside_of_dense_polynomial_chart ℂ _ _ W.toOver.left B.left B.hom
    f.left inferInstance inferInstance inferInstance finiteParameterChartOver.left hj
    finiteParameterChart_isDominant.denseRange finiteParameterChartOver.w J hJ

#print axioms genericSmoothnessOverComplexProjectiveLine

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
