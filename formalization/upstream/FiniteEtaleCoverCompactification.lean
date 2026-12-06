import MumfordUpstream.RelativeNormalizationOpenSquare
import MumfordUpstream.RelativeNormalizationGenericSource
import MumfordUpstream.FiniteEtaleOpenFunctionField
import MumfordUpstream.FiniteNormalProjectiveLineCover
import OAI.AlgebraicGeometry.Divisors.LineBundles.NormalizationFunctorTo
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Relative.NormalizationLocal
import OAI.AlgebraicGeometry.NumericalDimension.ProjectiveCurves

/-! Compactification of the actual finite étale Hilbert multisection. -/

namespace MumfordUpstream.FiniteCoverCompactification

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.Cycles.Functoriality.FunctionFields.Construction
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Normalization.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev B : CS := Over.mk (ProjectiveLine.structureMap ℂ)

private theorem finite_fromNormalization_congr {A Y : Scheme.{0}} {p q : A ⟶ Y}
    [QuasiCompact p] [QuasiSeparated p] [QuasiCompact q] [QuasiSeparated q]
    (h : p = q) (hq : IsFinite q.fromNormalization) : IsFinite p.fromNormalization := by
  subst q
  exact hq

private theorem normal_stalks_normalization_congr {A Y : Scheme.{0}} {p q : A ⟶ Y}
    [QuasiCompact p] [QuasiSeparated p] [QuasiCompact q] [QuasiSeparated q]
    (h : p = q) (hq : ∀ x : q.normalization, IsIntegrallyClosed (q.normalization.presheaf.stalk x)) :
    ∀ x : p.normalization, IsIntegrallyClosed (p.normalization.presheaf.stalk x) := by
  subst q
  exact hq

/-- A finite dominant cover of an open of the projective line by a
smooth integral complex curve has a projective smooth completion.
The Cartesian square retains the complete finite cover over the open. -/
theorem finiteSmoothCoverCompactification {S T : CS} (j : S ⟶ B) (ν : T ⟶ S)
    [IsOpenImmersion j.left] [IsIntegral S.left] [IsIntegral T.left] [IsFinite ν.left]
    [Smooth T.hom] (hν : ν.left (genericPoint T.left) = genericPoint S.left) :
    ∃ (E : IntegralProjectiveVariety) (i : T ⟶ E.toOver) (νbar : E.toOver ⟶ B),
      E.complexDimension = 1 ∧ IsFinite νbar.left ∧ IsOpenImmersion i.left ∧
      i ≫ νbar = ν ≫ j ∧ IsPullback ν.left i.left j.left νbar.left := by
  let : Nonempty B.left := ⟨ProjectiveLine.chartMap ℂ false (⊥ : PrimeSpectrum (Polynomial ℂ))⟩
  let : IsIntegral B.left := by
    change IsIntegral (Proj (MvPolynomial.homogeneousSubmodule Bool ℂ))
    apply OAI.NumericalDimensionOneCurveAux.proj_integral
    intro h
    let x : B.left := ProjectiveLine.chartMap ℂ false (⊥ : PrimeSpectrum (Polynomial ℂ))
    exact x.not_irrelevant_le (h ▸ bot_le)
  let : IsProper B.hom := ProjectiveLine.structureMap_isProper ℂ
  let : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  let : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  let : IsNoetherian B.left := {}
  let : NoetherianSpace S.left := j.left.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let f : T.left ⟶ B.left := ν.left ≫ j.left
  let : QuasiCompact f := inferInstanceAs (QuasiCompact (ν.left ≫ j.left))
  let : QuasiSeparated f := inferInstanceAs (QuasiSeparated (ν.left ≫ j.left))
  let : Smooth B.hom := complexProjectiveLine_smooth
  let hη : f (genericPoint T.left) = genericPoint B.left :=
    (congrArg j.left hν).trans (genericPoint_eq_of_isOpenImmersion j.left)
  let a := genericMap T.left
  let q := a ≫ f
  let : Algebra B.left.functionField T.left.functionField := (genericFieldMap f hη).hom.toAlgebra
  let : Module.Finite B.left.functionField T.left.functionField :=
    finiteOpen_functionField_finite ν.left j.left hη
  let r := OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Relative.Normalization.fieldGenericMap
    B.left T.left.functionField
  have hqr : q = r :=
    (OAI.AlgebraicGeometry.Divisors.LineBundles.NormalizationFunctorTo.BundleCycles.NormalizationFunctor.genericMap_square f hη).symm
  let : IsFinite q.fromNormalization := finite_fromNormalization_congr hqr
    (OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Relative.Normalization.relativeNormalizationMap_isFinite
      B.left T.left.functionField B.hom)
  have hN : ∀ x : q.normalization, IsIntegrallyClosed (q.normalization.presheaf.stalk x) :=
    normal_stalks_normalization_congr hqr
      (OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Relative.NormalizationLocal.stalk_integrallyClosed
        B.left T.left.functionField)
  let : IsDominant q := by
    constructor
    rw [denseRange_iff_closure_range, ← Set.univ_subset_iff, ← genericPoint_spec B.left]
    apply closure_mono
    exact Set.singleton_subset_iff.mpr ⟨IsLocalRing.closedPoint T.left.functionField, by
      change f (a _) = _
      rw [genericMap_apply, hη]⟩
  let hd : IsDominant q.fromNormalization := by
    have hD : IsDominant (q.toNormalization ≫ q.fromNormalization) := by
      rw [q.toNormalization_fromNormalization]
      infer_instance
    exact IsDominant.of_comp q.toNormalization q.fromNormalization
  let : Surjective q.fromNormalization := inferInstance
  let d := q.fromNormalization
  let E := finiteOverProjectiveLine_variety d hN
  let νbar : E.toOver ⟶ B := Over.homMk d rfl
  let g := normalizationViaSource a f
  let : IsIso g := normalizationViaGenericSource_isIso T.hom f (by
    intro U hU
    rw [hη]
    exact ((genericPoint_spec B.left).mem_open_set_iff U.isOpen).mpr (by simpa using hU))
  let i₀ : T.left ⟶ q.normalization := f.toNormalization ≫ inv g
  have hβ : i₀ ≫ g = f.toNormalization := by
    change (f.toNormalization ≫ inv g) ≫ g = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hTod : i₀ ≫ d = f := by
    change i₀ ≫ q.fromNormalization = f
    rw [← normalizationViaSource_comp a f, ← Category.assoc, hβ, f.toNormalization_fromNormalization]
  let i : T ⟶ E.toOver := Over.homMk i₀ (by
    change i₀ ≫ d ≫ B.hom = _
    rw [← Category.assoc, hTod, Category.assoc, j.w, ν.w])
  obtain ⟨hOpen,hPull⟩ := relativeNormalization_open_square ν.left j.left
  let : IsOpenImmersion f.toNormalization := hOpen
  have hPull' : IsPullback ν.left f.toNormalization j.left f.fromNormalization := hPull
  have hSquare : IsPullback ν.left i₀ j.left d := by
    refine hPull'.of_iso' (Iso.refl _) (Iso.refl _) (asIso g) (Iso.refl _)
      (by simp) ?_ (by simp) ?_
    · change 𝟙 T.left ≫ f.toNormalization = i₀ ≫ g
      exact (Category.id_comp _).trans hβ.symm
    · change g ≫ f.fromNormalization = d ≫ 𝟙 B.left
      exact (normalizationViaSource_comp a f).trans (Category.comp_id _).symm
  exact ⟨E, i, νbar, finiteOverProjectiveLine_variety_dimension d hN,
    inferInstanceAs (IsFinite d), inferInstanceAs (IsOpenImmersion i₀),
    Over.OverMorphism.ext hTod, hSquare⟩

theorem finiteEtaleCoverCompactification {S T : CS} (j : S ⟶ B) (ν : T ⟶ S)
    [IsOpenImmersion j.left] [IsIntegral T.left] [IsFinite ν.left] [Etale ν.left] :
    ∃ (E : IntegralProjectiveVariety) (i : T ⟶ E.toOver) (νbar : E.toOver ⟶ B),
      E.complexDimension = 1 ∧ IsFinite νbar.left ∧ IsOpenImmersion i.left ∧
      i ≫ νbar = ν ≫ j ∧ IsPullback ν.left i.left j.left νbar.left := by
  let : Smooth B.hom := complexProjectiveLine_smooth
  let : Smooth T.hom := by
    rw [← ν.w, ← j.w, ← Category.assoc]
    infer_instance
  let : Nonempty S.left := ⟨ν.left (genericPoint T.left)⟩
  let : Nonempty B.left := ⟨j.left (ν.left (genericPoint T.left))⟩
  let : IsIntegral B.left := by
    change IsIntegral (Proj (MvPolynomial.homogeneousSubmodule Bool ℂ))
    apply OAI.NumericalDimensionOneCurveAux.proj_integral
    intro h
    let x : B.left := ProjectiveLine.chartMap ℂ false (⊥ : PrimeSpectrum (Polynomial ℂ))
    exact x.not_irrelevant_le (h ▸ bot_le)
  let : IsIntegral S.left := isIntegral_of_isOpenImmersion j.left
  exact finiteSmoothCoverCompactification j ν
    (genericPoint_eq_of_isOpenMap ν.left ν.left.isOpenMap)

#print axioms finiteSmoothCoverCompactification
#print axioms finiteEtaleCoverCompactification

end

end MumfordUpstream.FiniteCoverCompactification
