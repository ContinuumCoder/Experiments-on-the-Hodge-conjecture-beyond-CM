import MumfordUpstream.CubicWitnessStrictSmoothStructure
import MumfordUpstream.CubicWitnessCommonComplexBase

/-! Off the two centers, the actual algebraic strict divisor is an
open subscheme of the original compact cubic, with its original map
to the ambient and to the complex base. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicDivisorGlobal CubicAlgebraicFormsModel CubicAlgebraicDivisorOverlap
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev X := witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev cubic := cubicDivisorToAmbient witnessCoefficients

theorem witnessStrictOutside_isPullback :
    let m := M h₀ h₁ hA hdet D hD
    ∃ f : pullback m.outside.ι cubic ⟶ X h₀ h₁ hA hdet D hD,
      IsPullback f (pullback.fst m.outside.ι cubic) (J h₀ h₁ hA hdet D hD) m.outsideInclusion := by
  let m := M h₀ h₁ hA hdet D hD
  let U := m.outside
  let k := m.outsideInclusion
  let d := cubic
  let a := pullback.fst U.ι d
  let b := pullback.snd U.ι d
  let p := pullback.fst m.toBase d
  let t := pullback.snd m.toBase d
  let R := witnessGlobalRegularPullback h₀ h₁ hA hdet D hD
  have hk : k ≫ m.toBase = U.ι := m.modelInclusion_toBase true
  have hV : IsPullback b a d (k ≫ m.toBase) := by
    rw [hk]
    exact (IsPullback.of_hasPullback U.ι d).flip
  let r := pullback.lift (a ≫ k) b (by rw [Category.assoc]; exact hV.w.symm)
  have hr₀ : r ≫ p = a ≫ k := pullback.lift_fst _ _ _
  have hr₁ : r ≫ t = b := pullback.lift_snd _ _ _
  have hT : IsPullback (r ≫ t) a d (k ≫ m.toBase) := hr₁.symm ▸ hV
  have hR := hT.of_right hr₀ (IsPullback.of_hasPullback m.toBase d).flip
  let : IsOpenImmersion r := MorphismProperty.of_isPullback hR.flip inferInstance
  have hRange : r.opensRange = R := by
    have e := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hR.flip (⊤ : U.toScheme.Opens)
    rw [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.image_top_eq_opensRange] at e
    have h := m.outsideInclusion_preimage
    rw [U.opensRange_ι] at h
    rw [e, ← h, ← Scheme.Hom.comp_preimage]
    rfl
  let E := IsOpenImmersion.isoOfRangeEq r R.ι (by
    rw [← Scheme.Hom.coe_opensRange, hRange, ← Scheme.Hom.coe_opensRange, R.opensRange_ι])
  have hE : E.hom ≫ R.ι = r := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have H : IsPullback E.hom a (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD) k := by
    apply IsPullback.of_horiz_isIso_mono
    constructor
    change E.hom ≫ R.ι ≫ p = a ≫ k
    rw [← Category.assoc, hE, hr₀]
  have : IsProper m.toBase := witnessCompactModification_proper h₀ h₁ hA hdet D hD
  have : IsLocallyNoetherian CubicAlgebraicAmbient.cubicAmbientScheme :=
    LocallyOfFiniteType.isLocallyNoetherian cubicAmbientToComplex
  have : IsLocallyNoetherian m.globalModel := LocallyOfFiniteType.isLocallyNoetherian m.toBase
  let : IsClosedImmersion p := inferInstanceAs (IsClosedImmersion (pullback.fst m.toBase d))
  let : IsClosedImmersion a := inferInstanceAs (IsClosedImmersion (pullback.fst U.ι d))
  let : IsLocallyNoetherian (pullback m.toBase d) := LocallyOfFiniteType.isLocallyNoetherian p
  let : QuasiCompact (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD) :=
    inferInstanceAs (QuasiCompact (R.ι ≫ p))
  obtain ⟨g, hg⟩ := schemeImage_openBaseChange _ _ _ _ H.flip
  let E' := asIso a.toImage
  refine ⟨E'.hom ≫ g, hg.of_iso E'.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · simp
  · change a.imageι ≫ 𝟙 _ = E'.inv ≫ a
    have he : E'.hom ≫ a.imageι = a := a.toImage_imageι
    calc
      a.imageι ≫ 𝟙 _ = a.imageι := Category.comp_id _
      _ = E'.inv ≫ (E'.hom ≫ a.imageι) := (E'.inv_hom_id_assoc _).symm
      _ = E'.inv ≫ a := congrArg (E'.inv ≫ ·) he
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp] <;> rfl
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp] <;> rfl

/-- A complex point off the two centers factors through the same
native open as its image on the original compact cubic. -/
theorem witnessStrictOutside_liftPoint
    (w : Spec (.of ℂ) ⟶ X h₀ h₁ hA hdet D hD)
    (hw : ((w ≫ J h₀ h₁ hA hdet D hD) ≫ (M h₀ h₁ hA hdet D hD).toBase) (IsLocalRing.closedPoint ℂ) ∉
      witnessCompactPoints) :
    let m := M h₀ h₁ hA hdet D hD
    ∃ (f : pullback m.outside.ι cubic ⟶ X h₀ h₁ hA hdet D hD)
      (w' : Spec (.of ℂ) ⟶ pullback m.outside.ι cubic),
      IsPullback f (pullback.fst m.outside.ι cubic) (J h₀ h₁ hA hdet D hD) m.outsideInclusion ∧
        IsOpenImmersion f ∧ w' ≫ f = w ∧
        (w' ≫ pullback.snd m.outside.ι cubic) ≫ cubic = (w ≫ J h₀ h₁ hA hdet D hD) ≫ m.toBase := by
  let m := M h₀ h₁ hA hdet D hD
  let k := m.outsideInclusion
  let v := w ≫ J h₀ h₁ hA hdet D hD
  have hw' : v (IsLocalRing.closedPoint ℂ) ∈ k.opensRange := by
    rw [← m.outsideInclusion_preimage, m.outside.opensRange_ι]
    change (v ≫ m.toBase) (IsLocalRing.closedPoint ℂ) ∉ witnessCompactPoints
    exact hw
  have hr : Set.range v ⊆ Set.range k := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
    exact hw'
  let q := IsOpenImmersion.lift k v hr
  have hq : q ≫ k = v := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨f, H⟩ := witnessStrictOutside_isPullback h₀ h₁ hA hdet D hD
  let p := pullback.fst m.outside.ι cubic
  let w' := H.lift w q hq.symm
  have hf : w' ≫ f = w := H.lift_fst _ _ _
  have hp : w' ≫ p = q := H.lift_snd _ _ _
  refine ⟨f,w',H,MorphismProperty.of_isPullback H.flip inferInstance,hf,?_⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, hp]
  calc
    q ≫ m.outside.ι = q ≫ k ≫ m.toBase := congrArg (q ≫ ·) (m.modelInclusion_toBase true).symm
    _ = v ≫ m.toBase := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.toBase) hq)

#print axioms witnessStrictOutside_isPullback
#print axioms witnessStrictOutside_liftPoint

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
