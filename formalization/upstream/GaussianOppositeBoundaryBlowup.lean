import OAI.AlgebraicGeometry.Resolution.Blowups.Blowup.OverlapTransitions
import OAI.AlgebraicGeometry.Resolution.Blowups.Blowup.OverlapGlobalIntersection
import OAI.AlgebraicGeometry.Resolution.Blowups.TwoGeneratorBlowupCover
import OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineReciprocal

/-! Equal and opposite orders cancel on the native Rees blowup charts. -/

namespace MumfordUpstream.GaussianOppositeBoundaryBlowup

open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.PiExponent
open OAI.AlgebraicGeometry.Resolution.Blowups
open Blowup.Charts.Construction ExceptionalIdeal.Construction
open Blowup.ChartOverlap.Construction Blowup.OverlapTransitions.Construction
open Blowup.OverlapGlobalIntersection.Construction TwoGeneratorBlowupCover.Construction

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u

variable {R : Type u} [CommRing R] (I : Ideal R) (a b : I)

private theorem ratio_self (d : I) : blowupChartRatio I d d = 1 := by
  apply (blowupChart_exceptionalParameter_regular I d).left
  change blowupChartConstants I d d.val * blowupChartRatio I d d = blowupChartConstants I d d.val * 1
  exact (blowupChartConstants_mul_ratio I d d).trans (mul_one (M := blowupChart I d) _).symm

/-- The two native ratios on the actual Rees chart intersection multiply to one. -/
theorem overlap_ratio_mul_reciprocal :
    blowupChartOverlapLeft I b a (blowupChartRatio I b a) *
      blowupChartOverlapRight I b a (blowupChartRatio I a b) = 1 := by
  have h := blowupChartOverlap_ratio_transition I b a b
  rw [ratio_self, map_one] at h
  exact h.symm

/-- On the chart distinguished by the old pole coordinate, the equally
weighted exceptional factors are common to numerator and denominator. -/
theorem common_exceptional_factor (m : ℕ) (u : Rˣ) (N D : R) :
    let f := blowupChartConstants I b
    let e := f b.val
    let r := blowupChartRatio I b a
    f ((u : R) * a.val ^ m * N) = e ^ m * (f (u : R) * r ^ m * f N) ∧
      f (b.val ^ m * D) = e ^ m * f D := by
  dsimp only
  constructor
  · have hp : (blowupChartConstants I b b.val * blowupChartRatio I b a) ^ m =
        (blowupChartConstants I b b.val) ^ m * (blowupChartRatio I b a) ^ m :=
      mul_pow (M := blowupChart I b) _ _ _
    rw [map_mul, map_mul, map_pow, ← blowupChartConstants_mul_ratio I b a, hp]
    ring
  · rw [map_mul, map_pow]

def finiteChartValue (m : ℕ) (u : Rˣ) : blowupChart I b :=
  blowupChartConstants I b (u : R) * blowupChartRatio I b a ^ m

def reciprocalChartValue (m : ℕ) (u : Rˣ) : blowupChart I a :=
  blowupChartConstants I a (↑u⁻¹ : R) * blowupChartRatio I a b ^ m

/-- The residual (c) and (1/c) are regular on their respective native
charts and are inverses on the actual principal-open overlap. -/
theorem overlap_parameter_values (m : ℕ) (u : Rˣ) :
    blowupChartOverlapLeft I b a (finiteChartValue I a b m u) *
      blowupChartOverlapRight I b a (reciprocalChartValue I a b m u) = 1 := by
  unfold finiteChartValue reciprocalChartValue
  have hL : blowupChartOverlapLeft I b a (blowupChartRatio I b a ^ m) =
      (blowupChartOverlapLeft I b a (blowupChartRatio I b a)) ^ m := (blowupChartOverlapLeft I b a).map_pow _ _
  have hR : blowupChartOverlapRight I b a (blowupChartRatio I a b ^ m) =
      (blowupChartOverlapRight I b a (blowupChartRatio I a b)) ^ m := (blowupChartOverlapRight I b a).map_pow _ _
  have hP : (blowupChartOverlapLeft I b a (blowupChartRatio I b a) *
      blowupChartOverlapRight I b a (blowupChartRatio I a b)) ^ m =
      (blowupChartOverlapLeft I b a (blowupChartRatio I b a)) ^ m *
        (blowupChartOverlapRight I b a (blowupChartRatio I a b)) ^ m :=
    mul_pow (M := blowupChartOverlap I b a) _ _ _
  simp only [map_mul, blowupChartOverlapLeft_constants, blowupChartOverlapRight_constants, hL, hR]
  calc
    _ = blowupChartOverlapConstants I b a (u : R) * blowupChartOverlapConstants I b a (↑u⁻¹ : R) *
        (blowupChartOverlapLeft I b a (blowupChartRatio I b a) *
          blowupChartOverlapRight I b a (blowupChartRatio I a b)) ^ m := by rw [hP]; ring
    _ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one, overlap_ratio_mul_reciprocal]
      exact (one_mul (M := blowupChartOverlap I b a) _).trans (one_pow (M := blowupChartOverlap I b a) m)

section ProjectiveMaps

variable (k : Type u) [CommRing k] [Algebra k R]

private theorem reciprocalProjectiveMaps {A : Type u} [CommRing A] (g : k →+* A)
    (c d : A) (h : c * d = 1) :
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom g c)) ≫ ProjectiveLine.chartMap k false =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom g d)) ≫ ProjectiveLine.chartMap k true := by
  let e : Aˣ := ⟨c, d, h, by rw [mul_comm]; exact h⟩
  let v := LaurentPolynomial.eval₂ g e
  have h₀ : v.comp (ProjectiveLine.zeroPolynomialMap k) = Polynomial.eval₂RingHom g c := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [v, LaurentPolynomial.eval₂_C]
    · simp [v, e, LaurentPolynomial.eval₂_T]
  have h₁ : v.comp (ProjectiveLine.infinityPolynomialMap k) = Polynomial.eval₂RingHom g d := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [v, LaurentPolynomial.eval₂_C]
    · simp [v, e, LaurentPolynomial.eval₂_T]
  rw [← h₀, ← h₁]
  have hOverlap := congrArg (fun φ => Spec.map (CommRingCat.ofHom v) ≫ φ)
    (ProjectiveLine.reciprocalChart_compatibility k)
  change Spec.map (CommRingCat.ofHom v) ≫ (Spec.map (CommRingCat.ofHom (ProjectiveLine.zeroPolynomialMap k)) ≫
      ProjectiveLine.chartMap k false) =
    Spec.map (CommRingCat.ofHom v) ≫ (Spec.map (CommRingCat.ofHom (ProjectiveLine.infinityPolynomialMap k)) ≫
      ProjectiveLine.chartMap k true) at hOverlap
  simpa only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using hOverlap

def finiteChartParameter (m : ℕ) (u : Rˣ) :
    Spec (.of (blowupChart I b)) ⟶ ProjectiveLine.projectiveLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
    ((blowupChartConstants I b).comp (algebraMap k R)) (finiteChartValue I a b m u))) ≫
      ProjectiveLine.chartMap k false

def reciprocalChartParameter (m : ℕ) (u : Rˣ) :
    Spec (.of (blowupChart I a)) ⟶ ProjectiveLine.projectiveLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
    ((blowupChartConstants I a).comp (algebraMap k R)) (reciprocalChartValue I a b m u))) ≫
      ProjectiveLine.chartMap k true

/-- The regular finite and reciprocal parameter morphisms agree on the
literal overlap of the two Rees charts, including their exceptional locus. -/
theorem parameterCharts_agree (m : ℕ) (u : Rˣ) :
    Spec.map (CommRingCat.ofHom (blowupChartOverlapLeft I b a)) ≫ finiteChartParameter I a b k m u =
      Spec.map (CommRingCat.ofHom (blowupChartOverlapRight I b a)) ≫ reciprocalChartParameter I a b k m u := by
  unfold finiteChartParameter reciprocalChartParameter
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  let g := (blowupChartOverlapConstants I b a).comp (algebraMap k R)
  have hL : (blowupChartOverlapLeft I b a).comp (Polynomial.eval₂RingHom
      ((blowupChartConstants I b).comp (algebraMap k R)) (finiteChartValue I a b m u)) =
        Polynomial.eval₂RingHom g (blowupChartOverlapLeft I b a (finiteChartValue I a b m u)) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [g, blowupChartOverlapLeft_constants]
    · simp
  have hR : (blowupChartOverlapRight I b a).comp (Polynomial.eval₂RingHom
      ((blowupChartConstants I a).comp (algebraMap k R)) (reciprocalChartValue I a b m u)) =
        Polynomial.eval₂RingHom g (blowupChartOverlapRight I b a (reciprocalChartValue I a b m u)) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [g, blowupChartOverlapRight_constants]
    · simp
  rw [hL, hR]
  exact reciprocalProjectiveMaps k g _ _ (overlap_parameter_values I a b m u)

variable (hI : I = Ideal.span {a.val} ⊔ Ideal.span {b.val})

private abbrev pairCover := (pairBlowupAffineCover I a b hI).openCover

private def parameterOnPairChart (m : ℕ) (u : Rˣ) (i : (pairCover I a b hI).I₀) :
    (pairCover I a b hI).X i ⟶ ProjectiveLine.projectiveLine k :=
  match i with
  | none => finiteChartParameter I a b k m u
  | some _ => reciprocalChartParameter I a b k m u

private theorem parameterOnPairChart_compatible (m : ℕ) (u : Rˣ) (i j : (pairCover I a b hI).I₀) :
    pullback.fst ((pairCover I a b hI).f i) ((pairCover I a b hI).f j) ≫ parameterOnPairChart I a b k hI m u i =
      pullback.snd ((pairCover I a b hI).f i) ((pairCover I a b hI).f j) ≫ parameterOnPairChart I a b k hI m u j := by
  let C := pairCover I a b hI
  let χ := parameterOnPairChart I a b k hI m u
  let ia : C.I₀ := some ⟨()⟩
  have hSame (e : C.I₀) : pullback.fst (C.f e) (C.f e) ≫ χ e = pullback.snd (C.f e) (C.f e) ≫ χ e := by
    apply congrArg (fun f => f ≫ χ e)
    apply (cancel_mono (C.f e)).mp
    exact pullback.condition
  have hCross : pullback.fst (C.f none) (C.f ia) ≫ χ none = pullback.snd (C.f none) (C.f ia) ≫ χ ia := by
    have h := congrArg (fun f => (blowupChartOverlapPullbackIso I b a).hom ≫ f) (parameterCharts_agree I a b k m u)
    rw [← Category.assoc, ← Category.assoc, blowupChartOverlapPullbackIso_left I b a,
      blowupChartOverlapPullbackIso_right I b a] at h
    exact h
  have hCross' : pullback.fst (C.f ia) (C.f none) ≫ χ ia = pullback.snd (C.f ia) (C.f none) ≫ χ none := by
    have h := congrArg (fun f => (pullbackSymmetry (C.f ia) (C.f none)).hom ≫ f) hCross
    simpa only [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc] using h.symm
  cases i <;> cases j
  · exact hSame none
  · rename_i j
    have hj : j = (⟨()⟩ : ULift.{u} Unit) := Subsingleton.elim _ _
    subst j
    exact hCross
  · rename_i i
    have hi : i = (⟨()⟩ : ULift.{u} Unit) := Subsingleton.elim _ _
    subst i
    exact hCross'
  · rename_i i j
    have h : i = j := Subsingleton.elim _ _
    subst j
    exact hSame (some i)

/-- The parameter is a genuine morphism on the blowup of a single opposing
pair over this affine chart. This construction uses the two Rees opens. -/
def parameterOnPairBlowup (m : ℕ) (u : Rˣ) :
    ReesGrading.Construction.affineBlowup I ⟶ ProjectiveLine.projectiveLine k :=
  (pairCover I a b hI).glueMorphisms (parameterOnPairChart I a b k hI m u)
    (parameterOnPairChart_compatible I a b k hI m u)

theorem parameterOnPairBlowup_finite (m : ℕ) (u : Rˣ) :
    (pairCover I a b hI).f none ≫ parameterOnPairBlowup I a b k hI m u = finiteChartParameter I a b k m u :=
  (pairCover I a b hI).ι_glueMorphisms _ _ none

theorem parameterOnPairBlowup_reciprocal (m : ℕ) (u : Rˣ) :
    (pairCover I a b hI).f (some ⟨()⟩) ≫ parameterOnPairBlowup I a b k hI m u = reciprocalChartParameter I a b k m u :=
  (pairCover I a b hI).ι_glueMorphisms _ _ (some ⟨()⟩)

end ProjectiveMaps

#print axioms common_exceptional_factor
#print axioms parameterCharts_agree
#print axioms parameterOnPairBlowup

end

end MumfordUpstream.GaussianOppositeBoundaryBlowup
