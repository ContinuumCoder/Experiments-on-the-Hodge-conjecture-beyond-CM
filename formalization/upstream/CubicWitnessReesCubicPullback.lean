import MumfordUpstream.CubicWitnessReesExceptionalOpen
import MumfordUpstream.CubicWitnessAffineDivisorRing
import MumfordUpstream.AffineSchemeImageFlatBaseChange
import MumfordUpstream.CubicAlgebraicAnalyticEquations

/-! The total transform of the actual compact cubic on every Rees chart
is the quotient by the pulled-back original cubic equation. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicDivisorGlobal CubicCompactAffineChart
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD

variable (a : witnessAffineCenterUnion h₀ h₁ hA hdet D)

private abbrev B := witnessReesChartRing h₀ h₁ hA hdet D a
private abbrev c := witnessReesChartConstants h₀ h₁ hA hdet D a
private abbrev I := witnessFiniteDivisorIdeal witnessCoefficients
private abbrev d := cubicDivisorToAmbient witnessCoefficients

abbrev witnessReesCubicEquation : B h₀ h₁ hA hdet D a :=
  c h₀ h₁ hA hdet D a (witnessFiniteAffineEquation witnessCoefficients)

abbrev witnessReesCubicRing := B h₀ h₁ hA hdet D a ⧸ I.map (c h₀ h₁ hA hdet D a)

theorem witnessReesCubicIdeal_eq :
    I.map (c h₀ h₁ hA hdet D a) = Ideal.span {witnessReesCubicEquation h₀ h₁ hA hdet D a} := by
  rw [show I = Ideal.span {witnessFiniteAffineEquation witnessCoefficients} from rfl,
    Ideal.map_span, Set.image_singleton]

abbrev witnessReesCubicInclusion :
    Spec (.of (witnessReesCubicRing h₀ h₁ hA hdet D a)) ⟶ Spec (.of (B h₀ h₁ hA hdet D a)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))

theorem witnessReesCubic_isPullback :
    let m := (M h₀ h₁ hA hdet D hD).toBase
    ∃ l : Spec (.of (witnessReesCubicRing h₀ h₁ hA hdet D a)) ⟶ pullback m d,
      IsPullback l (witnessReesCubicInclusion h₀ h₁ hA hdet D a)
        (pullback.fst m d) (witnessReesCompactChart h₀ h₁ hA hdet D hD a) := by
  let B₀ := B h₀ h₁ hA hdet D a
  let f : NewtonAmbientRing →+* B₀ := c h₀ h₁ hA hdet D a
  letI : Algebra NewtonAmbientRing B₀ := f.toAlgebra
  let e := affineQuotientPullbackIso (S := B₀) I
  let Q := witnessFiniteDivisorRingIso witnessCoefficients
  let q := Spec.map (CommRingCat.ofHom f)
  let s := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let i := (witnessFiniteAffineDivisorInclusion witnessCoefficients).left
  let w := witnessReesCubicInclusion h₀ h₁ hA hdet D a
  let u := e.hom ≫ pullback.snd q s ≫ Q.inv
  let m := (M h₀ h₁ hA hdet D hD).toBase
  let j := witnessReesCompactChart h₀ h₁ hA hdet D hD a
  let v := compactCubicAffineOpenAt witnessCoefficients false
  have hQ : Q.hom ≫ s = i := witnessFiniteDivisorRingIso_inclusion witnessCoefficients
  have he : e.hom ≫ pullback.fst q s = w := affineQuotientPullbackIso_fst (S := B₀) I
  have h₁' : IsPullback u w i q := by
    refine ((IsPullback.of_hasPullback q s).flip).of_iso e.symm Q.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change pullback.snd q s ≫ Q.inv = e.inv ≫ e.hom ≫ pullback.snd q s ≫ Q.inv
      rw [e.inv_hom_id_assoc]
    · change pullback.fst q s ≫ 𝟙 _ = e.inv ≫ w
      rw [Category.comp_id, ← he, e.inv_hom_id_assoc]
    · change s ≫ 𝟙 _ = Q.inv ≫ i
      rw [Category.comp_id, ← hQ, Q.inv_hom_id_assoc]
    · simp
  have hJ : j ≫ m = q ≫ witnessFiniteAffineEmbedding :=
    witnessReesCompactChart_over h₀ h₁ hA hdet D hD a
  have H : IsPullback (u ≫ v) w d (j ≫ m) := by
    rw [hJ]
    exact h₁'.paste_horiz (witnessFiniteAffineDivisorInclusion_isPullback witnessCoefficients).flip
  let l := pullback.lift (w ≫ j) (u ≫ v) (by
    rw [Category.assoc]
    exact H.w.symm)
  have hl₁ : l ≫ pullback.fst m d = w ≫ j := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd m d = u ≫ v := pullback.lift_snd _ _ _
  have H' : IsPullback (l ≫ pullback.snd m d) w d (j ≫ m) := by
    rw [hl₂]
    exact H
  exact ⟨l, H'.of_right hl₁ (IsPullback.of_hasPullback m d).flip⟩

#print axioms witnessReesCubic_isPullback

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
