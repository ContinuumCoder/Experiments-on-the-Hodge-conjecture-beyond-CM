import MumfordUpstream.CubicWitnessReesCubicPullback
import MumfordUpstream.CubicWitnessAlgebraicStrictTransform
import MumfordUpstream.CubicAlgebraicFormsModel

/-! The actual global strict-transform image restricts on every original
Rees chart to the image of the localized affine cubic equation. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicDivisorGlobal CubicAlgebraicDivisorOverlap
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD

variable (a : witnessAffineCenterUnion h₀ h₁ hA hdet D)

private abbrev B := witnessReesChartRing h₀ h₁ hA hdet D a
private abbrev C := witnessReesCubicRing h₀ h₁ hA hdet D a
private abbrev t := witnessReesExceptionalParameter h₀ h₁ hA hdet D a
private abbrev w := witnessReesCubicInclusion h₀ h₁ hA hdet D a
private abbrev e : C h₀ h₁ hA hdet D a := Ideal.Quotient.mk _ (t h₀ h₁ hA hdet D a)

abbrev witnessReesRegularCubicRing := Localization.Away (e h₀ h₁ hA hdet D a)

private abbrev openCubic :
    Spec (.of (witnessReesRegularCubicRing h₀ h₁ hA hdet D a)) ⟶ Spec (.of (C h₀ h₁ hA hdet D a)) :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

def witnessReesRegularCubicInclusion :
    Spec (.of (witnessReesRegularCubicRing h₀ h₁ hA hdet D a)) ⟶ Spec (.of (B h₀ h₁ hA hdet D a)) :=
  openCubic h₀ h₁ hA hdet D a ≫ w h₀ h₁ hA hdet D a

private abbrev W := Spec (.of (C h₀ h₁ hA hdet D a))
private abbrev U : (W h₀ h₁ hA hdet D a).Opens := PrimeSpectrum.basicOpen (e h₀ h₁ hA hdet D a)

private theorem witnessReesRegularCubic_isPullback :
    ∃ l : Spec (.of (witnessReesRegularCubicRing h₀ h₁ hA hdet D a)) ⟶
        (witnessGlobalRegularPullback h₀ h₁ hA hdet D hD).toScheme,
      IsPullback l (witnessReesRegularCubicInclusion h₀ h₁ hA hdet D a)
        (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD) (witnessReesCompactChart h₀ h₁ hA hdet D hD a) := by
  obtain ⟨l, hl⟩ := witnessReesCubic_isPullback h₀ h₁ hA hdet D hD a
  let U₀ := U h₀ h₁ hA hdet D a
  let V := witnessGlobalRegularPullback h₀ h₁ hA hdet D hD
  let m := (M h₀ h₁ hA hdet D hD).toBase
  let j := witnessReesCompactChart h₀ h₁ hA hdet D hD a
  let w₀ := w h₀ h₁ hA hdet D a
  let p := pullback.fst m (cubicDivisorToAmbient witnessCoefficients)
  have hU : l ⁻¹ᵁ V = U₀ := by
    change l ⁻¹ᵁ ((p ≫ m) ⁻¹ᵁ witnessModelOutside) = _
    rw [← Scheme.Hom.comp_preimage, ← Category.assoc]
    have h : l ≫ p = w₀ ≫ j := hl.w
    rw [h, Category.assoc, Scheme.Hom.comp_preimage, witnessReesCompactChart_outside]
    exact SpecMap_preimage_basicOpen (CommRingCat.ofHom (Ideal.Quotient.mk _)) _
  let E := (W h₀ h₁ hA hdet D a).isoOfEq hU
  let Q := basicOpenIsoSpecAway (R := .of (C h₀ h₁ hA hdet D a)) (e h₀ h₁ hA hdet D a)
  let F := Q.symm
  let G := F ≪≫ E.symm
  let v := openCubic h₀ h₁ hA hdet D a
  let r := G.hom ≫ (l ∣_ V)
  have hF : G.hom ≫ (l ⁻¹ᵁ V).ι = v := by
    change (F.hom ≫ E.inv) ≫ (l ⁻¹ᵁ V).ι = _
    rw [Category.assoc, Scheme.isoOfEq_inv_ι _ hU]
    have hQ : Q.hom ≫ v = U₀.ι :=
      basicOpenIsoSpecAway_hom_SpecMap (R := .of (C h₀ h₁ hA hdet D a)) (e h₀ h₁ hA hdet D a)
    calc
      F.hom ≫ U₀.ι = Q.inv ≫ (Q.hom ≫ v) := congrArg (Q.inv ≫ ·) hQ.symm
      _ = v := Q.inv_hom_id_assoc v
  have hp : IsPullback r v V.ι l := by
    refine (isPullback_morphismRestrict l V).of_iso G.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · change (l ∣_ V) ≫ 𝟙 _ = G.inv ≫ G.hom ≫ (l ∣_ V)
      rw [Category.comp_id, Iso.inv_hom_id_assoc]
    · change (l ⁻¹ᵁ V).ι ≫ 𝟙 _ = G.inv ≫ v
      rw [Category.comp_id, ← hF, Iso.inv_hom_id_assoc]
    · simp
    · simp
  exact ⟨r, hp.paste_vert hl⟩

/-- The principal localized cubic on an original affine Rees chart has
the scheme image given by the restriction of the actual compact strict
transform. The comparison includes the inclusion into the ambient chart. -/
theorem witnessReesStrictImage_isPullback :
    ∃ l : (witnessReesRegularCubicInclusion h₀ h₁ hA hdet D a).image ⟶
        witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD,
      IsPullback l (witnessReesRegularCubicInclusion h₀ h₁ hA hdet D a).imageι
        (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD)
        (witnessReesCompactChart h₀ h₁ hA hdet D hD a) := by
  let m := M h₀ h₁ hA hdet D hD
  let g := pullback.fst m.toBase (cubicDivisorToAmbient witnessCoefficients)
  have : IsProper m.toBase := witnessCompactModification_proper h₀ h₁ hA hdet D hD
  have : IsLocallyNoetherian CubicAlgebraicAmbient.cubicAmbientScheme :=
    LocallyOfFiniteType.isLocallyNoetherian CubicAlgebraicFormsModel.cubicAmbientToComplex
  have : IsLocallyNoetherian m.globalModel := LocallyOfFiniteType.isLocallyNoetherian m.toBase
  have : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion (pullback.fst m.toBase
    (cubicDivisorToAmbient witnessCoefficients)))
  have : IsLocallyNoetherian (pullback m.toBase (cubicDivisorToAmbient witnessCoefficients)) :=
    LocallyOfFiniteType.isLocallyNoetherian g
  have : QuasiCompact (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD) :=
    inferInstanceAs (QuasiCompact ((witnessGlobalRegularPullback h₀ h₁ hA hdet D hD).ι ≫ g))
  let : IsOpenImmersion (witnessReesCompactChart h₀ h₁ hA hdet D hD a) :=
    inferInstanceAs (IsOpenImmersion (witnessReesLocalChart h₀ h₁ hA hdet D hD a ≫ m.localInclusion))
  obtain ⟨l, h⟩ := witnessReesRegularCubic_isPullback h₀ h₁ hA hdet D hD a
  exact schemeImage_openBaseChange _ _ _ _ h.flip

#print axioms witnessReesStrictImage_isPullback

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
