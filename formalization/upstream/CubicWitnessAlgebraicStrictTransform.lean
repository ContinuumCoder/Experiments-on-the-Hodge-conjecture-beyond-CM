import MumfordUpstream.CubicWitnessLocalModification
import MumfordUpstream.SchemeImageOpenBaseChange

/-! The scheme-theoretic strict transform and its restriction to the finite affine chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicDivisorGlobal CubicAlgebraicDivisorOverlap
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y := witnessModificationLocalOver h₀ h₁ hA hdet D hD
private abbrev π := witnessModificationLocalProjection h₀ h₁ hA hdet D hD
private abbrev i := witnessFiniteAffineDivisorInclusion witnessCoefficients
private abbrev T := pullback (π h₀ h₁ hA hdet D hD).left i.left
private abbrev a := pullback.fst (π h₀ h₁ hA hdet D hD).left i.left
private abbrev b := pullback.snd (π h₀ h₁ hA hdet D hD).left i.left

/-- The inverse image of the cubic away from the two centers in the finite chart. -/
def witnessFiniteStrictRegularOpen : (T h₀ h₁ hA hdet D hD).Opens :=
  (a h₀ h₁ hA hdet D hD ≫ (π h₀ h₁ hA hdet D hD).left ≫ witnessFiniteAffineEmbedding) ⁻¹ᵁ
    witnessModelOutside

/-- The open inverse image mapped into the finite ambient modification. -/
abbrev witnessFiniteStrictParameter :=
  (witnessFiniteStrictRegularOpen h₀ h₁ hA hdet D hD).ι ≫ a h₀ h₁ hA hdet D hD

/-- The strict transform in the finite affine modification is the
scheme-theoretic image of the inverse cubic outside the two centers. -/
def witnessFiniteAlgebraicStrictTransform : Over (Spec (.of ℂ)) :=
  Over.mk ((witnessFiniteStrictParameter h₀ h₁ hA hdet D hD).imageι ≫ (Y h₀ h₁ hA hdet D hD).hom)

def witnessFiniteAlgebraicStrictInclusion :
    witnessFiniteAlgebraicStrictTransform h₀ h₁ hA hdet D hD ⟶ Y h₀ h₁ hA hdet D hD :=
  Over.homMk (witnessFiniteStrictParameter h₀ h₁ hA hdet D hD).imageι rfl

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev F := cubicDivisorToAmbient witnessCoefficients
private abbrev G := pullback (M h₀ h₁ hA hdet D hD).toBase F
private abbrev pG := pullback.fst (M h₀ h₁ hA hdet D hD).toBase F
private abbrev qG := pullback.snd (M h₀ h₁ hA hdet D hD).toBase F

private def globalRegular : (G h₀ h₁ hA hdet D hD).Opens :=
  (pG h₀ h₁ hA hdet D hD ≫ (M h₀ h₁ hA hdet D hD).toBase) ⁻¹ᵁ witnessModelOutside

private abbrev globalParameter :=
  (globalRegular h₀ h₁ hA hdet D hD).ι ≫ pG h₀ h₁ hA hdet D hD

abbrev witnessGlobalRegularPullback := globalRegular h₀ h₁ hA hdet D hD

abbrev witnessGlobalStrictParameter := globalParameter h₀ h₁ hA hdet D hD

/-- The global algebraic strict transform in the actual compact
modification is the image of the inverse divisor off the centers. -/
def witnessGlobalAlgebraicStrictTransform : Scheme :=
  (globalParameter h₀ h₁ hA hdet D hD).image

def witnessGlobalAlgebraicStrictInclusion :
    witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD ⟶ (M h₀ h₁ hA hdet D hD).globalModel :=
  (globalParameter h₀ h₁ hA hdet D hD).imageι

private def totalToGlobal : T h₀ h₁ hA hdet D hD ⟶ G h₀ h₁ hA hdet D hD := by
  let a' := a h₀ h₁ hA hdet D hD
  let b' := b h₀ h₁ hA hdet D hD
  let m := M h₀ h₁ hA hdet D hD
  refine pullback.lift (a' ≫ m.localInclusion) (b' ≫ CubicCompactAffineChart.compactCubicAffineOpenAt witnessCoefficients false) ?_
  have ht : a' ≫ m.localMap = b' ≫ i.left := pullback.condition
  calc
    _ = (a' ≫ m.localMap) ≫ m.baseInclusion := by
      change (a' ≫ m.localInclusion) ≫ m.toBase = _
      rw [Category.assoc, m.local_isPullback.w, Category.assoc]
    _ = (b' ≫ i.left) ≫ witnessFiniteAffineEmbedding := congrArg (· ≫ witnessFiniteAffineEmbedding) ht
    _ = _ := by simp only [Category.assoc, witnessFiniteAffineDivisorInclusion_embedding]

private theorem totalToGlobal_isPullback :
    IsPullback (totalToGlobal h₀ h₁ hA hdet D hD) (a h₀ h₁ hA hdet D hD) (pG h₀ h₁ hA hdet D hD)
      (M h₀ h₁ hA hdet D hD).localInclusion := by
  let m := M h₀ h₁ hA hdet D hD
  let a' := a h₀ h₁ hA hdet D hD
  let b' := b h₀ h₁ hA hdet D hD
  let v := CubicCompactAffineChart.compactCubicAffineOpenAt witnessCoefficients false
  let g := totalToGlobal h₀ h₁ hA hdet D hD
  have hT : IsPullback b' a' i.left (π h₀ h₁ hA hdet D hD).left :=
    (IsPullback.of_hasPullback _ _).flip
  have h := hT.paste_horiz (witnessFiniteAffineDivisorInclusion_isPullback witnessCoefficients).flip
  have hFst : g ≫ pG h₀ h₁ hA hdet D hD = a' ≫ m.localInclusion := by
    unfold g totalToGlobal
    exact pullback.lift_fst _ _ _
  have hSnd : g ≫ qG h₀ h₁ hA hdet D hD = b' ≫ v := by
    unfold g totalToGlobal
    exact pullback.lift_snd _ _ _
  have hP : IsPullback (g ≫ qG h₀ h₁ hA hdet D hD) a' F (m.localInclusion ≫ m.toBase) := by
    rw [hSnd, m.local_isPullback.w]
    exact h
  exact hP.of_right hFst (IsPullback.of_hasPullback _ _).flip

private theorem regularPullback_isPullback :
    ∃ g : (witnessFiniteStrictRegularOpen h₀ h₁ hA hdet D hD).toScheme ⟶ (globalRegular h₀ h₁ hA hdet D hD).toScheme,
      IsPullback g (witnessFiniteStrictParameter h₀ h₁ hA hdet D hD) (globalParameter h₀ h₁ hA hdet D hD)
        (M h₀ h₁ hA hdet D hD).localInclusion := by
  let g := totalToGlobal h₀ h₁ hA hdet D hD
  let U := globalRegular h₀ h₁ hA hdet D hD
  let h := totalToGlobal_isPullback h₀ h₁ hA hdet D hD
  have hU : g ⁻¹ᵁ U = witnessFiniteStrictRegularOpen h₀ h₁ hA hdet D hD := by
    unfold U globalRegular witnessFiniteStrictRegularOpen
    rw [← Scheme.Hom.comp_preimage, ← Category.assoc, h.w, Category.assoc,
      (M h₀ h₁ hA hdet D hD).local_isPullback.w]
    rfl
  let e := (T h₀ h₁ hA hdet D hD).isoOfEq hU
  have h' : IsPullback (e.inv ≫ (g ∣_ U)) (witnessFiniteStrictRegularOpen h₀ h₁ hA hdet D hD).ι U.ι g := by
    refine (isPullback_morphismRestrict g U).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · exact (Category.comp_id _).trans (Scheme.isoOfEq_hom_ι _ hU).symm
    · simp
    · simp
  exact ⟨_, h'.paste_vert h⟩

/-- The finite strict transform is the base change of the compact strict transform. -/
theorem witnessFiniteAlgebraicStrict_isPullback :
    ∃ g : (witnessFiniteAlgebraicStrictTransform h₀ h₁ hA hdet D hD).left ⟶
        witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD,
      IsPullback g (witnessFiniteAlgebraicStrictInclusion h₀ h₁ hA hdet D hD).left
        (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD)
        (M h₀ h₁ hA hdet D hD).localInclusion := by
  let m := M h₀ h₁ hA hdet D hD
  let p := pG h₀ h₁ hA hdet D hD
  have : IsProper m.toBase := witnessCompactModification_proper h₀ h₁ hA hdet D hD
  have : IsLocallyNoetherian CubicAlgebraicAmbient.cubicAmbientScheme :=
    LocallyOfFiniteType.isLocallyNoetherian CubicAlgebraicFormsModel.cubicAmbientToComplex
  have : IsLocallyNoetherian m.globalModel := LocallyOfFiniteType.isLocallyNoetherian m.toBase
  have : IsClosedImmersion p := inferInstanceAs (IsClosedImmersion (pullback.fst m.toBase F))
  have : IsLocallyNoetherian (G h₀ h₁ hA hdet D hD) := LocallyOfFiniteType.isLocallyNoetherian p
  have : QuasiCompact (globalParameter h₀ h₁ hA hdet D hD) := inferInstanceAs
    (QuasiCompact ((globalRegular h₀ h₁ hA hdet D hD).ι ≫ p))
  obtain ⟨g, h⟩ := regularPullback_isPullback h₀ h₁ hA hdet D hD
  exact schemeImage_openBaseChange _ _ _ _ h.flip

#print axioms witnessFiniteAlgebraicStrict_isPullback

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
