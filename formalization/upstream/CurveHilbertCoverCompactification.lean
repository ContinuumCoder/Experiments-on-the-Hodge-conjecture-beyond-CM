import MumfordUpstream.GaussianRelativeProjectiveHilbert
import MumfordUpstream.CurveFiberHilbertParameter
import MumfordUpstream.GaussianSmoothParameterFamily

/-! A finite étale Hilbert multisection extends to a finite map of its
smooth projective completion over the original parameter line. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory Limits Polynomial TopologicalSpace
open Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianWeierstrassGraphComparison
open Set
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev A := Spec (.of ℂ[X])
private abbrev B := compactPeriodParameterLine

/-- Normalization of the projective line in a finite function-field
extension, in characteristic zero. On the specified smooth open it
recovers the original finite étale cover. -/
def CompactifyFiniteEtaleCoverOfLine : Prop :=
  ∀ {S T : CS} (j : S ⟶ B) (ν : T ⟶ S),
    IsOpenImmersion j.left → IsIntegral T.left → IsFinite ν.left → Etale ν.left →
    ∃ (E : Variety) (i : T ⟶ E.toOver) (νbar : E.toOver ⟶ B),
      E.complexDimension = 1 ∧ IsFinite νbar.left ∧ IsOpenImmersion i.left ∧
      i ≫ νbar = ν ≫ j ∧ IsPullback ν.left i.left j.left νbar.left

private abbrev affineBase := finiteParameterChartOver.left ≫ B.hom

/-- The chosen base open in the original affine coordinate. -/
abbrev hilbertCoverBase (U : A.Opens) : CS := Over.mk (U.ι ≫ affineBase)

def hilbertCoverBaseInclusion (U : A.Opens) : hilbertCoverBase U ⟶ B :=
  Over.homMk (U.ι ≫ finiteParameterChartOver.left) (by rw [Category.assoc]; rfl)

instance hilbertCoverBaseInclusion_open (U : A.Opens) :
    IsOpenImmersion (hilbertCoverBaseInclusion U).left := by
  let : IsOpenImmersion finiteParameterChartOver.left := OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
  exact inferInstanceAs (IsOpenImmersion (U.ι ≫ finiteParameterChartOver.left))

variable {X : Over A} {P : Polynomial ℚ} {D : Has.Core.ProjectivePresentation X}
  (H : ProjectiveHilbertFamily D P) (Z : H.Components)
  (T : IrreducibleCloseds (reducedSupportScheme (H.componentSupport Z))) (U : A.Opens)

private abbrev coverModel := reducedSupportι T ≫ H.componentMap Z
private abbrev coverRestricted := (coverModel H Z T) ∣_ U

/-- The actual restriction of the reduced Hilbert multisection. -/
abbrev hilbertMultisectionSource : CS :=
  Over.mk (coverRestricted H Z T U ≫ (hilbertCoverBase U).hom)

def hilbertMultisectionMap : hilbertMultisectionSource H Z T U ⟶ hilbertCoverBase U :=
  Over.homMk (coverRestricted H Z T U) rfl

/-- The open selected in the Hilbert multisection, kept over the whole
original affine chart for the universal family. -/
abbrev hilbertMultisectionOverAffine : Over A :=
  Over.mk (coverRestricted H Z T U ≫ U.ι)

def hilbertMultisectionToComponent : hilbertMultisectionOverAffine H Z T U ⟶
    Over.mk (H.componentMap Z) :=
  Over.homMk ((coverModel H Z T ⁻¹ᵁ U).ι ≫ reducedSupportι T) (by
    rw [Category.assoc]
    exact (morphismRestrict_ι (coverModel H Z T) U).symm)

/-- The actual closed surface family on the restricted Hilbert
multisection, obtained by the native base change. -/
def hilbertMultisectionFamily : Hilbert.Functor.Family X (hilbertMultisectionOverAffine H Z T U) :=
  Hilbert.Functor.pullbackFamily X (hilbertMultisectionToComponent H Z T U) (H.componentFamily Z)

theorem hilbertMultisectionFamily_pullback_universal :
    hilbertMultisectionFamily H Z T U =
      Hilbert.Functor.pullbackFamily X (hilbertMultisectionToComponent H Z T U ≫ H.componentToParameter Z)
        H.universal := by
  unfold hilbertMultisectionFamily ProjectiveHilbertFamily.componentFamily
  rw [Hilbert.Functor.pullbackFamily_comp]

theorem hilbertMultisectionFamily_isFamily :
    Hilbert.Functor.IsFamily X (hilbertMultisectionFamily H Z T U).val :=
  (hilbertMultisectionFamily H Z T U).property

/-- The smooth compactification does preserve the exact original
multisection, including its base change over the affine parameter. -/
theorem exists_compactHilbertMultisection
    (compactify : CompactifyFiniteEtaleCoverOfLine)
    (hη : genericPoint A ∈ U)
    (hFin : IsFinite (coverRestricted H Z T U))
    (hEt : Etale (coverRestricted H Z T U))
    (hSurj : Function.Surjective (coverRestricted H Z T U)) :
    ∃ (E : Variety) (i : hilbertMultisectionSource H Z T U ⟶ E.toOver)
      (νbar : E.toOver ⟶ B),
      E.complexDimension = 1 ∧ IsFinite νbar.left ∧ IsOpenImmersion i.left ∧
      i ≫ νbar = hilbertMultisectionMap H Z T U ≫ hilbertCoverBaseInclusion U ∧
      IsPullback (hilbertMultisectionMap H Z T U).left i.left (hilbertCoverBaseInclusion U).left νbar.left := by
  let f := coverModel H Z T
  let j := hilbertCoverBaseInclusion U
  let ν := hilbertMultisectionMap H Z T U
  let : IsOpenImmersion finiteParameterChartOver.left := OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (U.ι ≫ finiteParameterChartOver.left))
  obtain ⟨x,_⟩ := hSurj ⟨genericPoint A,hη⟩
  let : Nonempty (hilbertMultisectionSource H Z T U).left := ⟨x⟩
  let : IsIntegral (reducedSupportScheme T) := reducedSupportScheme_isIntegral T
  have hI : IsIntegral (hilbertMultisectionSource H Z T U).left :=
    isIntegral_of_isOpenImmersion (f ⁻¹ᵁ U).ι
  exact compactify j ν hj hI hFin hEt

#print axioms exists_compactHilbertMultisection

theorem hilbertCoverBaseInclusion_principalRange (g : ℂ[X]) :
    (hilbertCoverBaseInclusion (PrimeSpectrum.basicOpen g)).left.opensRange =
      (gaussianPrincipalParameterOpen g).opensRange := by
  let U : A.Opens := PrimeSpectrum.basicOpen g
  apply Opens.ext
  change Set.range (U.ι ≫ finiteParameterChartOver.left) =
    Set.range (gaussianPrincipalParameterOpen g)
  rw [gaussianPrincipalParameterOpen_range]
  change Set.range (finiteParameterChartOver.left ∘ U.ι) = _
  rw [Set.range_comp, Scheme.Opens.range_ι]

private theorem etale_restrict_of_originalSquare {E V T Y : Scheme.{0}}
    (f : E ⟶ Y) (a : V ⟶ Y) (j : T ⟶ E) (b : T ⟶ V)
    [IsOpenImmersion a] (h : IsPullback b j a f) (hb : Etale b) :
    Etale (f ∣_ a.opensRange) := by
  let e₁ : Arrow.mk b ≅ Arrow.mk (pullback.snd f a) :=
    Arrow.isoMk h.flip.isoPullback (Iso.refl _) (by
      change h.flip.isoPullback.hom ≫ pullback.snd f a = b ≫ 𝟙 _
      rw [Category.comp_id,h.flip.isoPullback_hom_snd])
  exact (MorphismProperty.arrow_mk_iso_iff (P := @Etale)
    (morphismRestrictOpensRange f a ≪≫ e₁.symm)).mpr hb

/-- For a principal parameter open, normalization produces a finite
compact cover étale over the literal chosen open in the projective line. -/
theorem exists_compactHilbertMultisection_etale_principal (g : ℂ[X]) (hg : g ≠ 0)
    (compactify : CompactifyFiniteEtaleCoverOfLine)
    (hFin : IsFinite (coverRestricted H Z T (PrimeSpectrum.basicOpen g)))
    (hEt : Etale (coverRestricted H Z T (PrimeSpectrum.basicOpen g)))
    (hSurj : Function.Surjective (coverRestricted H Z T (PrimeSpectrum.basicOpen g))) :
    ∃ (E : Variety) (i : hilbertMultisectionSource H Z T (PrimeSpectrum.basicOpen g) ⟶ E.toOver)
      (νbar : E.toOver ⟶ B),
      E.complexDimension = 1 ∧ IsFinite νbar.left ∧ IsOpenImmersion i.left ∧
      Etale (νbar.left ∣_ (gaussianPrincipalParameterOpen g).opensRange) ∧
      Nonempty (νbar.left ⁻¹ᵁ (gaussianPrincipalParameterOpen g).opensRange) ∧
      i ≫ νbar = hilbertMultisectionMap H Z T (PrimeSpectrum.basicOpen g) ≫
        hilbertCoverBaseInclusion (PrimeSpectrum.basicOpen g) ∧
      IsPullback (hilbertMultisectionMap H Z T (PrimeSpectrum.basicOpen g)).left i.left
        (hilbertCoverBaseInclusion (PrimeSpectrum.basicOpen g)).left νbar.left := by
  let U : A.Opens := PrimeSpectrum.basicOpen g
  let x₀ : A := ⟨⊥,Ideal.isPrime_bot⟩
  have hx₀ : x₀ ∈ U := by
    change g ∉ (⊥ : Ideal ℂ[X])
    exact fun h => hg (Ideal.mem_bot.mp h)
  have hη : genericPoint A ∈ U :=
    ((genericPoint_spec A).mem_open_set_iff U.2).mpr (by simpa using (show (U : Set A).Nonempty from ⟨x₀,hx₀⟩))
  obtain ⟨E,i,νbar,hD,hF,hi,h,w⟩ := exists_compactHilbertMultisection H Z T U compactify hη hFin hEt hSurj
  let a := (hilbertCoverBaseInclusion U).left
  let : IsOpenImmersion finiteParameterChartOver.left := OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
  let : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (U.ι ≫ finiteParameterChartOver.left))
  have hRange : a.opensRange = (gaussianPrincipalParameterOpen g).opensRange :=
    hilbertCoverBaseInclusion_principalRange g
  have hEtale : Etale (νbar.left ∣_ a.opensRange) :=
    etale_restrict_of_originalSquare νbar.left a i.left (hilbertMultisectionMap H Z T U).left w hEt
  have hN : Nonempty (νbar.left ⁻¹ᵁ a.opensRange) := by
    obtain ⟨y,_⟩ := hSurj ⟨genericPoint A,hη⟩
    refine ⟨⟨i.left y,?_⟩⟩
    change νbar.left (i.left y) ∈ a.opensRange
    exact ⟨_,(congrArg (fun k => (k : hilbertMultisectionSource H Z T U ⟶ B).left y) h).symm⟩
  exact ⟨E,i,νbar,hD,hF,hi,hRange ▸ hEtale,hRange ▸ hN,h,w⟩

#print axioms exists_compactHilbertMultisection_etale_principal

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
