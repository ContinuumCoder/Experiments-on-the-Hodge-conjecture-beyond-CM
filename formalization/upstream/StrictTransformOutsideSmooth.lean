import MumfordUpstream.StrictTransformOutside
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Away from the modification, smoothness of the strict transform is the smoothness of the original divisor. -/

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits Mumford.Cubic.Toric

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {Y X S : Scheme.{0}} (M : OpenModification X) (d : Y ⟶ X) (p : X ⟶ S)
variable [IsClosedImmersion d] [QuasiCompact (strictTransformParameter M.toBase d M.outside)]

private abbrev X' := strictTransformScheme M.toBase d M.outside
private abbrev j := strictTransformInclusion M.toBase d M.outside

private theorem smoothLocus_eq_of_eq {U V : Scheme.{0}} {f g : U ⟶ V}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (h : f = g) :
    f.smoothLocus = g.smoothLocus := by
  subst g
  rfl

/-- At a geometric point in the unchanged open, the original point is
well defined and tests exactly the same relative smoothness condition. -/
theorem strictTransformSmoothLocus_outside {K : Type} [Field K]
    [LocallyOfFinitePresentation (d ≫ p)] [LocallyOfFinitePresentation (j M d ≫ M.toBase ≫ p)]
    (w : Spec (.of K) ⟶ X' M d)
    (hw : ((w ≫ j M d) ≫ M.toBase) (IsLocalRing.closedPoint K) ∈ M.outside) :
    ∃ r : Spec (.of K) ⟶ Y, (r ≫ d) = (w ≫ j M d) ≫ M.toBase ∧
      (w (IsLocalRing.closedPoint K) ∈ (j M d ≫ M.toBase ≫ p).smoothLocus ↔
        r (IsLocalRing.closedPoint K) ∈ (d ≫ p).smoothLocus) := by
  obtain ⟨f,H⟩ := strictTransform_outside_isPullback M d
  let a := pullback.fst M.outside.ι d
  let b := pullback.snd M.outside.ι d
  let : IsOpenImmersion f := MorphismProperty.of_isPullback H.flip inferInstance
  let : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (pullback.snd M.outside.ι d))
  let cp : ↥(Spec (.of K)) := IsLocalRing.closedPoint K
  have hRanges : f.opensRange = (j M d) ⁻¹ᵁ M.outsideInclusion.opensRange := by
    have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H.flip (⊤ : M.outside.toScheme.Opens)
    simpa only [Scheme.Hom.preimage_top,Scheme.Hom.image_top_eq_opensRange] using h
  have hRange : Set.range w ⊆ Set.range f := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z cp]
    change w cp ∈ f.opensRange
    rw [hRanges,← M.outsideInclusion_preimage,M.outside.opensRange_ι]
    exact hw
  let u := IsOpenImmersion.lift f w hRange
  have hU : u ≫ f = w := IsOpenImmersion.lift_fac _ _ _
  have hOutside : M.outsideInclusion ≫ M.toBase = M.outside.ι := M.modelInclusion_toBase true
  have hDiv : b ≫ d = a ≫ M.outside.ι := pullback.condition.symm
  have hBase : f ≫ j M d ≫ M.toBase = b ≫ d := by
    calc
      _ = (a ≫ M.outsideInclusion) ≫ M.toBase := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M.toBase) H.w)
      _ = a ≫ M.outside.ι := (Category.assoc _ _ _).trans (congrArg (a ≫ ·) hOutside)
      _ = _ := hDiv.symm
  refine ⟨u ≫ b,?_,?_⟩
  · change (u ≫ b) ≫ d = (w ≫ j M d) ≫ M.toBase
    rw [Category.assoc,← hBase,← Category.assoc u f,hU,Category.assoc]
  · rw [← hU]
    change u cp ∈ f ⁻¹ᵁ ((j M d ≫ M.toBase ≫ p).smoothLocus) ↔ u cp ∈ b ⁻¹ᵁ ((d ≫ p).smoothLocus)
    rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.preimage_smoothLocus_eq]
    have h : f ≫ j M d ≫ M.toBase ≫ p = b ≫ d ≫ p := by
      simpa only [Category.assoc] using congrArg (· ≫ p) hBase
    rw [smoothLocus_eq_of_eq h]

#print axioms strictTransformSmoothLocus_outside

end
end AlgebraicGeometry
