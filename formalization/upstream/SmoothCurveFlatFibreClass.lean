import MumfordUpstream.FlatSurfaceCycleSpecialization
import MumfordUpstream.FlatFibreBettiFromPrincipalOpen
import MumfordUpstream.SmoothCurvePointParameter

/-! Ordinary Betti restriction of a flat family along the fibre of an
arbitrary smooth complex curve, using a centered étale parameter. -/

namespace MumfordUpstream.SmoothCurveFlatFibreClass

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open MumfordUpstream.FlatSurfaceCycleSpecialization
open MumfordUpstream.FlatFibreBettiFromPrincipalOpen
open MumfordUpstream.PolynomialFibrePrincipalOpen MumfordUpstream.SmoothCurvePointParameter
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev Variety := Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety

local instance smoothCurveSpecializationFibreSmooth (F : Variety) : Smooth F.toOver.hom :=
  F.presentation.smooth

/-- The ordinary Betti restriction in a smooth curve needs only the
flatness and the support bound in that fibre. -/
theorem smoothCurveFlatFibreClass {X S : CS} [IsIntegral S.left] [Smooth S.hom] [IsNoetherian S.left]
    [IsIntegral X.left] [Smooth X.hom] [IsNoetherian X.left] [MetrizableSpace (schemeComplexPoints X)]
    (f : X ⟶ S) (hdim : TranscendenceDimension.schemeTranscendenceDimension S.hom = 1)
    (hs : Smooth f.left) (I : X.left.IdealSheafData) [IsNoetherian I.subscheme]
    (hFlat : Flat (I.subschemeι ≫ f.left)) (s : schemeComplexPoints S) (F : Variety)
    [IsIntegral F.toOver.left] (v : F.toOver ⟶ X)
    (hv : IsPullback v.left F.toOver.hom f.left s.left)
    (hn : 3 + 2 = TranscendenceDimension.schemeTranscendenceDimension X.hom)
    (hd : 2 + 2 = TranscendenceDimension.schemeTranscendenceDimension F.toOver.hom)
    [IsNoetherian F.toOver.left] [IsNoetherian (I.comap v.left).subscheme]
    (hFibre : ∀ C : irreducibleComponents (I.comap v.left).subscheme,
      SupportDimension.supportTranscendenceDimension (irreducibleSetEquivPoints.symm
        (CurveFlatFamilyFundamentalCycle.componentPoint F.toOver (I.comap v.left) C)) F.toOver.hom ≤ 2) :
    Betti.Scheme.schemeBettiMap Q 4 v
      (Divisors.LineBundles.Scheme.GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass
        X 3 2 hn (CurveFlatFamilyFundamentalCycle.subschemeCycle X I 3)) =
      Divisors.LineBundles.Scheme.GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass
        F.toOver 2 2 hd (CurveFlatFamilyFundamentalCycle.subschemeCycle F.toOver (I.comap v.left) 2) := by
  let : Smooth f.left := hs
  let : Flat (I.subschemeι ≫ f.left) := hFlat
  let : Smooth F.toOver.hom := F.presentation.smooth
  let : MetrizableSpace (schemeComplexPoints F.toOver) := inferInstanceAs (MetrizableSpace F.analyticSpace)
  have hδ : Betti.AffineDimension.Realization.functionFieldDifferentialDimension S.hom = 1 := by
    rw [← TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension]
    exact hdim
  obtain ⟨T, j, p, s₀, hj, hp, hsJ, hsP⟩ := exists_centered_analytic_point_parameter S hδ s
  let : IsOpenImmersion j := hj
  let : Etale p := hp
  let Y := pullback f.left j
  let i := pullback.fst f.left j
  let q := pullback.snd f.left j
  let hY := IsPullback.of_hasPullback f.left j
  have hc : v.left ≫ f.left = (F.toOver.hom ≫ s₀) ≫ j := by
    rw [Category.assoc, hsJ]
    exact hv.w
  let u := hY.lift v.left (F.toOver.hom ≫ s₀) hc
  have hui : u ≫ i = v.left := hY.lift_fst _ _ _
  have huq : u ≫ q = F.toOver.hom ≫ s₀ := hY.lift_snd _ _ _
  have hYF : IsPullback u F.toOver.hom q s₀ := by
    have hOuter : IsPullback (u ≫ i) F.toOver.hom f.left (s₀ ≫ j) := by
      rw [hui, hsJ]
      exact hv
    exact hOuter.of_right huq hY
  obtain ⟨U, w, hw, hwp⟩ := exists_principalFibreNeighborhood p s₀ hsP q u F.toOver.hom hYF
  let k := (q ⁻¹ᵁ U).ι
  let a := k ≫ i
  let g := (q ∣_ U) ≫ U.ι ≫ p
  have hg : g = k ≫ q ≫ p := morphismRestrict_ι_assoc q U p
  have hwv : w ≫ a = v.left := by
    rw [← Category.assoc, hw, hui]
  let w₀ : F.toOver ⟶ Over.mk (a ≫ X.hom) := Over.homMk w (by
    change w ≫ a ≫ X.hom = F.toOver.hom
    rw [← Category.assoc, hwv, v.w])
  let : Flat g := hg.symm ▸ inferInstanceAs (Flat (k ≫ q ≫ p))
  let J := I.comap a
  let o : J.subscheme ⟶ I.subscheme := (I.comapIso a).hom ≫ pullback.snd a I.subschemeι
  let : IsOpenImmersion o := inferInstanceAs (IsOpenImmersion ((I.comapIso a).hom ≫ pullback.snd a I.subschemeι))
  have ho : J.subschemeι ≫ a = o ≫ I.subschemeι := by
    rw [← I.comapIso_hom_fst a, Category.assoc, pullback.condition]
    rfl
  let q₀ := J.subschemeι ≫ k ≫ q
  have hcomp : q₀ ≫ j = o ≫ I.subschemeι ≫ f.left := by
    calc
      q₀ ≫ j = J.subschemeι ≫ k ≫ q ≫ j := by simp only [q₀, Category.assoc]
      _ = (J.subschemeι ≫ a) ≫ f.left := by
        rw [← hY.w]
        simp only [a, i, Category.assoc]
      _ = _ := by rw [ho, Category.assoc]
  have hpull : IsPullback (𝟙 J.subscheme) q₀ (o ≫ I.subschemeι ≫ f.left) j :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, hcomp]⟩
  let : Flat q₀ := MorphismProperty.of_isPullback hpull
    (inferInstanceAs (Flat (o ≫ I.subschemeι ≫ f.left)))
  let : Flat (J.subschemeι ≫ g) := by
    rw [hg, ← Category.assoc J.subschemeι, ← Category.assoc _ q p, Category.assoc J.subschemeι k q]
    exact inferInstanceAs (Flat (q₀ ≫ p))
  exact principal_fibre_class_from_open I v a w₀ hwv g 0 hwp 2 2 hn hd hFibre

theorem classicalFlatSurfaceCycleFibre : ClassicalFlatSurfaceCycleFibre := by
  intro X S _ _ _ _ _ _ _ f hdim hs _ I _ hFlat _ s F _ v hv hn hd _ _ _ hFibre
  exact smoothCurveFlatFibreClass f hdim hs I hFlat s F v hv hn hd hFibre

#print axioms classicalFlatSurfaceCycleFibre

end
end MumfordUpstream.SmoothCurveFlatFibreClass
