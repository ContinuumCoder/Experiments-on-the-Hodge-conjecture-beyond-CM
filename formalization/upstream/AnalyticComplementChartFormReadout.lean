import MumfordUpstream.AnalyticComplementChartOrdinarySections
import MumfordUpstream.HolomorphicBettiIntegrationNaturality

/-! The ordinary chart section comparison is pullback of actual
holomorphic forms along the map of the complementary opens. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MumfordUpstream.AnalyticOpenModuleRestriction
open MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.HolomorphicBettiIntegration
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev T (Z : Over complexBase) := schemeComplexPoints Z
private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] := RegularSmoothness.NativeModel Z

variable {Y V Z W : Over complexBase}
  [IsIntegral Y.left] [Smooth Y.hom] [IsIntegral V.left] [Smooth V.hom]
  [IsIntegral Z.left] [Smooth Z.hom] [IsIntegral W.left] [Smooth W.hom]
  (j : V ⟶ Y) (j' : W ⟶ Z) (f : Z ⟶ Y) (u : W ⟶ V)
  [IsOpenImmersion j.left] [IsOpenImmersion j'.left] [IsOpenImmersion f.left]
  [IsOpenImmersion u.left] (h : u ≫ j = j' ≫ f)

local instance compOpen {T₁ T₂ T₃ : Over complexBase} (a : T₁ ⟶ T₂) (b : T₂ ⟶ T₃)
    [IsOpenImmersion a.left] [IsOpenImmersion b.left] : IsOpenImmersion (a ≫ b).left :=
  inferInstanceAs (IsOpenImmersion (a.left ≫ b.left))

private abbrev B₀ (B : Opens (T Z)) := (openImageFunctor f).obj B
private abbrev read (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (U : Opens (T X)) :=
  SheafSections.holomorphicSheafSectionIso (E X) (T X) U

private theorem opens_eq_congr {a b : W ⟶ Y} [IsOpenImmersion a.left] [IsOpenImmersion b.left]
    (h : a = b) (B : Opens (T Y)) : preimageOpen a B = preimageOpen b B := by
  subst b
  rfl

private theorem preimage_eq_image (B : Opens (T Z)) :
    preimageOpen (j' ≫ f) (B₀ f B) = preimageOpen j' B :=
  congrArg (fun C => preimageOpen j' C) (preimage_openImage f B)

private def transportForms {C D : Opens (T W)} (h : D = C) (n : ℕ) :
    DeRhamComplex.forms (E W) C n →ₗ[ℂ] DeRhamComplex.forms (E W) D n :=
  HolomorphicPullback.pullback (Opens.inclusion (le_of_eq h))
    (contMDiff_inclusion (I := 𝓘(ℂ,E W)) (n := ∞) (le_of_eq h)) n

private theorem transportForms_refl (C : Opens (T W)) (n : ℕ)
    (a : DeRhamComplex.forms (E W) C n) : transportForms rfl n a = a := by
  change HolomorphicPullback.pullback (id : C → C) _ n a = a
  rw [HolomorphicPullback.pullback_id]

private theorem ordinaryCochainsCongr_onForms {a b : W ⟶ Y}
    [IsOpenImmersion a.left] [IsOpenImmersion b.left] (h : a = b)
    (V : Opens (T Y)) (n : ℕ) (z : DeRhamComplex.forms (E W) (preimageOpen a V) n) :
    ((analyticOrdinaryCochainsCongr h).hom.f n).hom.app (op V) ((read W (preimageOpen a V) n).hom z) =
      (read W (preimageOpen b V) n).hom (transportForms (opens_eq_congr h V).symm n z) := by
  subst b
  rw [transportForms_refl]
  rfl

private theorem sectionTransport_onForms {C D : Opens (T Z)} (h : C = D) (n : ℕ)
    (z : DeRhamComplex.forms (E W) (preimageOpen j' C) n) :
    ((analyticOpenHolomorphicCochains j').X n).presheaf.map (eqToHom (congrArg op h))
        ((read W (preimageOpen j' C) n).hom z) =
      (read W (preimageOpen j' D) n).hom (transportForms (congrArg (preimageOpen j') h.symm) n z) := by
  subst D
  rw [transportForms_refl]
  simp

private theorem analyticComplementImageSections_onForms (B : Opens (T Z)) (n : ℕ)
    (z : DeRhamComplex.forms (E W) (preimageOpen (j' ≫ f) (B₀ f B)) n) :
    (analyticComplementImageSections j' f B n).hom
        ((read W (preimageOpen (j' ≫ f) (B₀ f B)) n).hom z) =
      (read W (preimageOpen j' B) n).hom (transportForms (preimage_eq_image j' f B).symm n z) :=
  sectionTransport_onForms j' (preimage_openImage f B) n z

/-- The chart form comes from an explicit holomorphic pullback and therefore
its ordinary Betti class is the pullback of the original class. -/
theorem analyticComplementChartOrdinarySectionMap_onForms (B : Opens (T Z)) (n : ℕ) :
    ∃ (a : preimageOpen j' B → preimageOpen j (B₀ f B))
      (ha : ContMDiff 𝓘(ℂ,E W) 𝓘(ℂ,E V) ∞ a),
      ∀ z : DeRhamComplex.forms (E V) (preimageOpen j (B₀ f B)) n,
        analyticComplementChartOrdinarySectionMap j j' f u h B n
            ((read V (preimageOpen j (B₀ f B)) n).hom z) =
          (read W (preimageOpen j' B) n).hom (HolomorphicPullback.pullback a ha n z) := by
  let U := B₀ f B
  let p := analyticOpenRestriction u (preimageOpen j U)
  let hp := analyticOpenRestriction_contMDiff u (preimageOpen j U)
  let q := Opens.inclusion (le_of_eq (opens_eq_congr h U).symm)
  let hq := contMDiff_inclusion (I := 𝓘(ℂ,E W)) (n := ∞) (le_of_eq (opens_eq_congr h U).symm)
  let r := Opens.inclusion (le_of_eq (preimage_eq_image j' f B).symm)
  let hr := contMDiff_inclusion (I := 𝓘(ℂ,E W)) (n := ∞) (le_of_eq (preimage_eq_image j' f B).symm)
  refine ⟨(p ∘ q) ∘ r,(hp.comp hq).comp hr,?_⟩
  intro z
  let b₁ := (read W (preimageOpen (u ≫ j) U) n).hom
  let b₂ := (read W (preimageOpen (j' ≫ f) U) n).hom
  let b₃ := (read W (preimageOpen j' B) n).hom
  let z₁ := HolomorphicPullback.pullback p hp n z
  let z₂ := HolomorphicPullback.pullback q hq n z₁
  let z₃ := HolomorphicPullback.pullback r hr n z₂
  let k := ((analyticOpenHolomorphicPullback u j).f n).hom.app (op U)
  let d := ((analyticOrdinaryCochainsCongr h).hom.f n).hom.app (op U)
  let e := (analyticComplementImageSections j' f B n).hom
  have h₁ : k ((read V (preimageOpen j U) n).hom z) = b₁ z₁ :=
    analyticOpenHolomorphicPullback_term_apply u j U n z
  have h₂ : d (b₁ z₁) = b₂ z₂ := ordinaryCochainsCongr_onForms h U n z₁
  have h₃ : e (b₂ z₂) = b₃ z₃ := analyticComplementImageSections_onForms j' f B n z₂
  have h₄ : z₃ = HolomorphicPullback.pullback ((p ∘ q) ∘ r) ((hp.comp hq).comp hr) n z := by
    have h₅ : HolomorphicPullback.pullback (p ∘ q) (hp.comp hq) n z = z₂ :=
      HolomorphicPullback.pullback_comp q hq p hp n z
    have h₆ : HolomorphicPullback.pullback ((p ∘ q) ∘ r) ((hp.comp hq).comp hr) n z =
        HolomorphicPullback.pullback r hr n (HolomorphicPullback.pullback (p ∘ q) (hp.comp hq) n z) :=
      HolomorphicPullback.pullback_comp r hr (p ∘ q) (hp.comp hq) n z
    exact (h₆.trans (congrArg (HolomorphicPullback.pullback r hr n) h₅)).symm
  change e (d (k ((read V (preimageOpen j U) n).hom z))) = _
  exact (congrArg (fun x => e (d x)) h₁).trans ((congrArg e h₂).trans (h₃.trans (congrArg b₃ h₄)))

#print axioms analyticComplementChartOrdinarySectionMap_onForms

/-- A nonzero period on the affine chart gives a nonzero period of
the original section on the corresponding open of the complement. -/
theorem analyticComplementChartOrdinarySectionMap_detectsPeriod (B : Opens (T Z))
    (v : ((analyticOpenHolomorphicCochains j).X 1).presheaf.obj (op (B₀ f B)))
    (hv : ((analyticOpenHolomorphicCochains j).d 1 2).hom.app (op (B₀ f B)) v = 0)
    (z' : Representatives.cochainCocycles (DeRhamComplex.complex (E W) (preimageOpen j' B)) 1)
    (hz' : analyticComplementChartOrdinarySectionMap j j' f u h B 1 v =
      (read W (preimageOpen j' B) 1).hom z'.val)
    (hb : holomorphicCohomologyToBetti (E W) (preimageOpen j' B) 1
      (Representatives.cochainClass _ 1 z') ≠ 0) :
    ∃ z : Representatives.cochainCocycles (DeRhamComplex.complex (E V) (preimageOpen j (B₀ f B))) 1,
      v = (read V (preimageOpen j (B₀ f B)) 1).hom z.val ∧
      holomorphicCohomologyToBetti (E V) (preimageOpen j (B₀ f B)) 1
        (Representatives.cochainClass _ 1 z) ≠ 0 := by
  let U := B₀ f B
  let b := read V (preimageOpen j U)
  let c := read W (preimageOpen j' B)
  let z₀ := (b 1).inv v
  have hz₀ : (b 1).hom z₀ = v := ConcreteCategory.congr_hom (b 1).inv_hom_id v
  let K := DeRhamComplex.complex (E V) (preimageOpen j U)
  have hd : K.d 1 2 z₀ = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (b 2).hom).1
    rw [map_zero]
    have hd₀ := analyticOpenHolomorphicCochains_d_apply j U 1 z₀
    change _ = (b 2).hom (K.d 1 2 z₀) at hd₀
    rw [hz₀,hv] at hd₀
    exact hd₀.symm
  let z : Representatives.cochainCocycles K 1 :=
    ⟨z₀,(Representatives.mem_cochainCocycles_iff K 1 z₀).mpr hd⟩
  obtain ⟨a,ha,hpull⟩ := analyticComplementChartOrdinarySectionMap_onForms j j' f u h B 1
  let p := HolomorphicPullback.pullbackCochainMap a ha
  have hp : RepresentativesNaturality.cochainCocycleMap p 1 z = z' := by
    apply Subtype.ext
    apply (ConcreteCategory.bijective_of_isIso (c 1).hom).1
    exact (hpull z₀).symm.trans ((congrArg (analyticComplementChartOrdinarySectionMap j j' f u h B 1)
      hz₀).trans hz')
  refine ⟨z,hz₀.symm,?_⟩
  intro hzero
  apply hb
  rw [← hp, holomorphicCocycleToBetti_pullback, hzero, map_zero]

#print axioms analyticComplementChartOrdinarySectionMap_detectsPeriod

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
