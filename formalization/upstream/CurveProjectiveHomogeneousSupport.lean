import OAI.AlgebraicGeometry.HilbertScheme.Presentations.ChartHomogeneousIdeal
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Polynomial.ProjectiveCoefficientMap
import Mathlib.AlgebraicGeometry.Properties

/-! Homogeneous equations of a reduced projective subscheme, read on the
standard affine charts. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open HomogeneousLocalization
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open ChartHomogeneousIdeal.GradedHilbert
open Hilbert.Polynomial.GradedHilbert

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {n : ℕ}

private abbrev G := grading K n
private abbrev P := Proj (G (K := K) (n := n))
private abbrev U (i : Fin (n + 1)) := Proj.basicOpen (G (K := K)) (MvPolynomial.X i)

private theorem standardChart_exists (x : (P (K := K) (n := n))) :
    ∃ i : Fin (n + 1), x ∈ U (K := K) i := by
  by_contra! h
  have hspan : Ideal.span (Set.range (MvPolynomial.X (R := K) : Fin (n + 1) → _)) ≤
      x.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    by_contra hi
    exact h i (show x ∈ U (K := K) i from hi)
  exact x.not_irrelevant_le
    (Polynomial.ProjectiveCoefficientMap.GradedHilbert.polynomial_irrelevant_le_span_variables.trans hspan)

private theorem coordinateFraction_basicOpen (i : Fin (n + 1)) (d : ℕ)
    (f : G (K := K) (n := n) d) :
    (P (K := K)).basicOpen ((Proj.awayToSection (G (K := K)) (MvPolynomial.X i)).hom
      (Projective.IdealRecovery.GradedHilbert.coordinateFraction i d f)) =
      U (K := K) i ⊓ Proj.basicOpen (G (K := K)) f.val := by
  apply Opens.ext
  ext x
  refine (Scheme.mem_basicOpen'' (P (K := K)) _ x).trans ?_
  change (∃ hx : x ∈ U (K := K) i, IsUnit _) ↔
    x ∈ U (K := K) i ∧ f.val ∉ x.asHomogeneousIdeal
  have hu (hx : x ∈ U (K := K) i) :
      IsUnit ((P (K := K)).presheaf.germ (U (K := K) i) x hx
        ((Proj.awayToSection (G (K := K)) (MvPolynomial.X i)).hom
          (Projective.IdealRecovery.GradedHilbert.coordinateFraction i d f))) ↔
      f.val ∉ x.asHomogeneousIdeal := by
    let z := Projective.IdealRecovery.GradedHilbert.coordinateFraction i d f
    have he := congrArg (fun a => CommRingCat.Hom.hom a z)
      (ProjectiveSpectrum.Proj.awayToSection_germ (G (K := K)) (MvPolynomial.X i) x hx)
    change (P (K := K)).presheaf.germ (U (K := K) i) x hx
      ((Proj.awayToSection (G (K := K)) (MvPolynomial.X i)).hom z) = _ at he
    change IsUnit ((P (K := K)).presheaf.germ (U (K := K) i) x hx
        ((Proj.awayToSection (G (K := K)) (MvPolynomial.X i)).hom z)) ↔ _
    rw [he, CommRingCat.comp_apply]
    change IsUnit ((Proj.stalkIso' (G (K := K)) x).symm
      (HomogeneousLocalization.mapId (G (K := K)) (Submonoid.powers_le.mpr hx) z)) ↔ _
    rw [isUnit_map_iff, ← HomogeneousLocalization.isUnit_iff_isUnit_val]
    unfold z
    rw [Projective.IdealRecovery.GradedHilbert.coordinateFraction, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.mapId, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
      Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff]
    rfl
  exact ⟨fun ⟨hx, h⟩ => ⟨hx, (hu hx).mp h⟩, fun ⟨hx, h⟩ => ⟨hx, (hu hx).mpr h⟩⟩

theorem homogeneousIdealOfSheaf_ker_mem_iff {X : Scheme.{0}} [IsReduced X]
    (e : X ⟶ (P (K := K) (n := n))) [IsClosedImmersion e]
    {d : ℕ} (f : G (K := K) (n := n) d) :
    f.val ∈ (homogeneousIdealOfSheaf e.ker).toIdeal ↔
      ∀ x : X, f.val ∈ (e x).asHomogeneousIdeal.toIdeal := by
  change f.val ∈ (chartHomogeneousIdeal (projectiveChartIdeal e.ker)).toIdeal ↔ _
  rw [mem_chartHomogeneousIdeal _ f.property]
  have hChart (i : Fin (n + 1)) :
      Dehomogenization.GradedHilbert.dehomogenize i f.val ∈ projectiveChartIdeal e.ker i ↔
      e ⁻¹ᵁ (U (K := K) i ⊓ Proj.basicOpen (G (K := K)) f.val) = ⊥ := by
    rw [← coordinateFraction_basicOpen i d f, projectiveChartIdeal,
      Ideal.mem_comap, e.ker_apply, RingHom.mem_ker,
      Dehomogenization.GradedHilbert.dehomogenize_homogeneous _ f.property,
      e.preimage_basicOpen, basicOpen_eq_bot_iff]
  simp_rw [hChart]
  constructor
  · intro h x
    obtain ⟨i, hi⟩ := standardChart_exists (e x)
    by_contra hn
    have hmem : x ∈ e ⁻¹ᵁ (U (K := K) i ⊓ Proj.basicOpen (G (K := K)) f.val) := ⟨hi, hn⟩
    rw [h i] at hmem
    exact hmem
  · intro h i
    apply le_antisymm _ bot_le
    intro x hx
    exact hx.2 (h x)

theorem homogeneousIdealOfSheaf_ker_eq_genericPoint {X : Scheme.{0}} [IsIntegral X]
    (e : X ⟶ (P (K := K) (n := n))) [IsClosedImmersion e] :
    homogeneousIdealOfSheaf e.ker = (e (genericPoint X)).asHomogeneousIdeal := by
  apply HomogeneousIdeal.ext'
  intro d f hf
  change f ∈ (homogeneousIdealOfSheaf e.ker).toIdeal ↔
    f ∈ (e (genericPoint X)).asHomogeneousIdeal.toIdeal
  refine (homogeneousIdealOfSheaf_ker_mem_iff e (⟨f, hf⟩ : G (K := K) d)).trans ?_
  refine ⟨fun h => h (genericPoint X), fun h x => ?_⟩
  have he := (genericPoint_specializes x).map e.continuous
  have hle := (ProjectiveSpectrum.le_iff_mem_closure (G (K := K)) _ _).mpr
    (specializes_iff_mem_closure.mp he)
  exact (show (e (genericPoint X)).asHomogeneousIdeal.toIdeal ≤
    (e x).asHomogeneousIdeal.toIdeal from hle) h

#print axioms homogeneousIdealOfSheaf_ker_mem_iff
#print axioms homogeneousIdealOfSheaf_ker_eq_genericPoint

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
