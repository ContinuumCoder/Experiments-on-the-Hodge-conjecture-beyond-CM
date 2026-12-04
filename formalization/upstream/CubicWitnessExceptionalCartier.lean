import MumfordUpstream.AffineRegularPrincipalDescent
import MumfordUpstream.AffineEtaleOverlap
import MumfordUpstream.CubicWitnessCenterComplexPoints
import MumfordUpstream.CubicWitnessNewtonBoundaryChart
import MumfordUpstream.CubicWitnessStrictNewtonLocal
import OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle
import OAI.AlgebraicGeometry.Resolution.Blowups.Blowup.Cover

/-! The reduced exceptional ideal of the compact modification has
regular principal equations in the Zariski topology. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD

private theorem compactReesChart_covers_localModel (w : (M h₀ h₁ hA hdet D hD).localModel) :
    ∃ i : witnessAffineCenterUnion h₀ h₁ hA hdet D,
      w ∈ Set.range (witnessReesLocalChart h₀ h₁ hA hdet D hD i) := by
  let I := witnessAffineCenterUnion h₀ h₁ hA hdet D
  have hI : Ideal.span (Set.range (fun x : I => (x : NewtonAmbientRing))) = I := by
    rw [show Set.range (fun x : I => (x : NewtonAmbientRing)) = (I : Set NewtonAmbientRing) from
      Subtype.range_coe]
    exact le_antisymm (Ideal.span_le.mpr (fun _ h => h)) Ideal.subset_span
  let C := GeneratedBlowupCover.Construction.affineBlowupGeneratorAffineCover I (fun x : I => x) hI
  exact ⟨C.cover.idx w, C.cover.covers w⟩

private theorem regularPrincipal_at_commonComparisonPoint
    {B : Type} [CommRing B] {Y : Scheme}
    (f g : NewtonAmbientRing →+* B) (π : Y ⟶ Spec (.of B))
    (a : Y ⟶ (M h₀ h₁ hA hdet D hD).globalModel) (b : Y ⟶ witnessNewtonScheme)
    (hf : Etale (Spec.map (CommRingCat.ofHom f))) (hg : Etale (Spec.map (CommRingCat.ofHom g)))
    (ha : IsPullback a π (M h₀ h₁ hA hdet D hD).toBase
      (Spec.map (CommRingCat.ofHom g) ≫ witnessFiniteAffineEmbedding))
    (hb : IsPullback b π witnessNewtonToAmbient (Spec.map (CommRingCat.ofHom f)))
    (hJ : (witnessAffineCenterUnion h₀ h₁ hA hdet D).map g = ampleMonomialIdeal.map f)
    (y : Y) :
    let X := (M h₀ h₁ hA hdet D hD).globalModel
    let I := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
    ∃ U : X.affineOpens, a y ∈ U.1 ∧ ∃ t : Γ(X, U.1), IsRegular t ∧ I.ideal U = Ideal.span {t} := by
  let m := M h₀ h₁ hA hdet D hD
  let X := m.globalModel
  let I := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
  let : IsProper m.toBase := witnessCompactModification_proper h₀ h₁ hA hdet D hD
  let : IsLocallyNoetherian cubicAmbientScheme := LocallyOfFiniteType.isLocallyNoetherian cubicAmbientToComplex
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian m.toBase
  have hB : I.comap a = newtonExceptionalIdeal.comap b :=
    commonNewton_reducedBoundary_comap_eq h₀ h₁ hA hdet D hD f g hJ π a b hf hg ha hb
  let gSpec : Spec (.of B) ⟶ ambientNewtonSpace := Spec.map (CommRingCat.ofHom g)
  let : Etale gSpec := hg
  let : Etale a := MorphismProperty.of_isPullback ha.flip
    (inferInstanceAs (Etale (gSpec ≫ witnessFiniteAffineEmbedding)))
  let : Etale b := MorphismProperty.of_isPullback hb.flip hf
  let J := witnessAffineCenterUnion h₀ h₁ hA hdet D
  have hJ₀ : J ≠ ⊥ := by
    intro he
    let η : Spec (.of NewtonAmbientRing) := ⟨⊥, Ideal.isPrime_bot⟩
    have hη : η ∈ PrimeSpectrum.zeroLocus (J : Set NewtonAmbientRing) := by
      change J ≤ η.asIdeal
      rw [he]
    change η ∈ PrimeSpectrum.zeroLocus
      (witnessAffineCenterUnion h₀ h₁ hA hdet D : Set NewtonAmbientRing) at hη
    rw [witnessAffineCenterUnion_zeroLocus h₀ h₁ hA hdet D hD] at hη
    obtain ⟨c,hc⟩ := hη
    have hX : MvPolynomial.X (4 : Fin 5) ∈ (witnessFinitePoint c).asIdeal := by
      change eval (actualFramedCenter (witnessRows ℂ) 8 c) (MvPolynomial.X (4 : Fin 5)) = 0
      rw [eval_X]
      fin_cases c <;> rfl
    rw [hc] at hX
    exact X_ne_zero (4 : Fin 5) hX
  let : IsIntegral m.localModel := Blowup.Cover.Construction.affineBlowup_integral J hJ₀
  have hC : a ≫ m.toBase = (π ≫ gSpec) ≫ m.baseInclusion :=
    ha.w.trans (Category.assoc _ _ _).symm
  let a' := m.local_isPullback.lift a (π ≫ gSpec) hC
  have ha' : a' ≫ m.localInclusion = a := m.local_isPullback.lift_fst _ _ _
  obtain ⟨c,z₀,hz₀⟩ := compactReesChart_covers_localModel h₀ h₁ hA hdet D hD (a' y)
  let R := CommRingCat.of (witnessReesChartRing h₀ h₁ hA hdet D c)
  let i₀ := witnessReesLocalChart h₀ h₁ hA hdet D hD c
  let i := witnessReesCompactChart h₀ h₁ hA hdet D hD c
  let : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (i₀ ≫ m.localInclusion))
  have hax : a y ∈ Set.range i := by
    refine ⟨z₀,?_⟩
    change m.localInclusion (i₀ z₀) = a y
    rw [hz₀, ← Scheme.Hom.comp_apply, ha']
  obtain ⟨k,hk⟩ := polynomialNewtonChart_covers (b y)
  obtain ⟨S,e,u,v,he,hyE,hu,hv,hEu,hEv⟩ :=
    exists_affine_etale_overlap a b i (witnessNewtonPolynomialChart k) hax hk
  obtain ⟨z,hz⟩ := hyE
  have hcart := compactExceptionalIdeal_commonPolynomialChart h₀ h₁ hA hdet D hD a b hB k e v hEv
  rw [hEu, Scheme.IdealSheafData.comap_comp] at hcart
  let : Nonempty (Spec R) := ⟨z₀⟩
  let : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion i₀
  let : IsDomain R := Function.Injective.isDomain (Scheme.ΓSpecIso R).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).injective
  let : IsLocallyNoetherian (Spec R) := isLocallyNoetherian_of_isOpenImmersion i
  let : IsNoetherianRing Γ(Spec R, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).surjective
  let : Etale (Spec.map u) := hu
  let : Algebra (MvPolynomial (Fin 5) ℂ) S := v.hom.toAlgebra
  let : Module.Flat (MvPolynomial (Fin 5) ℂ) S := RingHom.flat_algebraMap_iff.mp
    ((HasRingHomProperty.Spec_iff (P := @Flat) (φ := v)).mp (show Flat (Spec.map v) from by
      let : Etale (Spec.map v) := hv
      infer_instance))
  have hn : chartExceptionalEquation k ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => X_ne_zero i)
  have hreg : IsRegular (chartExceptionalEquation k) :=
    ⟨fun _ _ he => mul_left_cancel₀ hn he, fun _ _ he => mul_right_cancel₀ hn he⟩
  have ht : IsRegular (v.hom (chartExceptionalEquation k)) := Mumford.isRegular_algebraMap_of_flat hreg
  obtain ⟨U,hU,t,ht,hker⟩ := affineIdeal_regularPrincipal_from_flatChart
    (I.comap i) u z (v.hom (chartExceptionalEquation k)) ht hcart
  obtain ⟨V,hV,t',ht',hV'⟩ := regularPrincipalIdeal_transport_openImmersion I i U hU t ht hker
  have hxV : i (Spec.map u z) = a y := by
    change (Spec.map u ≫ i) z = a y
    rw [← hEu]
    exact congrArg a hz
  exact ⟨V, hxV ▸ hV, t', ht', hV'⟩

/-- The radical of the pulled-back center ideal is an effective Cartier ideal
on the compact modification. The local equations are on actual affine opens. -/
theorem witnessCompactExceptionalIdeal_locallyRegularPrincipal
    (x : (M h₀ h₁ hA hdet D hD).globalModel) :
    let X := (M h₀ h₁ hA hdet D hD).globalModel
    let I := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ t : Γ(X, U.1), IsRegular t ∧ I.ideal U = Ideal.span {t} := by
  let m := M h₀ h₁ hA hdet D hD
  let X := m.globalModel
  let I := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
  by_cases hx : m.toBase x ∈ witnessCompactPoints
  · obtain ⟨j,hx⟩ := hx
    obtain ⟨d,a,b,ha,hb,hf,hg,hJ,p,_,hp₁⟩ :=
      witnessCompactModification_commonNewton_etale h₀ h₁ hA hdet D j hD
    let B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d
    let g := witnessOriginalEtaleMap h₀ h₁ hA hdet D j d
    let gSpec : Spec (.of B) ⟶ ambientNewtonSpace := Spec.map (CommRingCat.ofHom g)
    let y₀ : ↥(Spec (.of B)) := Spec.map (CommRingCat.ofHom p) witnessComplexBasePoint
    have hy₀ : (gSpec ≫ witnessFiniteAffineEmbedding) y₀ = m.toBase x := by
      have hEq : Spec.map (CommRingCat.ofHom p) ≫ gSpec =
          Spec.map (CommRingCat.ofHom (eval (actualFramedCenter (witnessRows ℂ) 8 j))) := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hp₁]
      change witnessFiniteAffineEmbedding ((Spec.map (CommRingCat.ofHom p) ≫ gSpec) witnessComplexBasePoint) =
        m.toBase x
      rw [hEq]
      exact hx
    obtain ⟨y,hy,_⟩ := Scheme.exists_preimage_of_isPullback ha x y₀ hy₀.symm
    have hCartier := regularPrincipal_at_commonComparisonPoint h₀ h₁ hA hdet D hD
      (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d)
      (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d)
      (ReesGrading.Construction.affineBlowupToSpec
        (ampleMonomialIdeal.map (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d)))
      a b hf (by exact hg) (by exact ha) (by exact hb) (by exact hJ) y
    rw [hy] at hCartier
    exact hCartier
  · have hn : x ∉ I.support := by
      change x ∉ ((compactCubicCenterIdeal h₀ h₁ hA hdet D).comap m.toBase).radical.support
      rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap]
      change m.toBase x ∉ ((compactCubicCenterIdeal h₀ h₁ hA hdet D).support : Set cubicAmbientScheme)
      rwa [compactCubicCenterIdeal_support h₀ h₁ hA hdet D hD]
    let C := X.affineCover
    let l := C.idx x
    let U : X.affineOpens := ⟨C.f l ''ᵁ ⊤, (isAffineOpen_top (C.X l)).image_of_isOpenImmersion _⟩
    have hxU : x ∈ U.1 := ⟨(C.covers x).choose, trivial, (C.covers x).choose_spec⟩
    have hz := mt (I.mem_support_iff_of_mem hxU).mpr hn
    rw [Scheme.mem_zeroLocus_iff] at hz
    push Not at hz
    obtain ⟨s,hs,hsx⟩ := hz
    let V := X.affineBasicOpen s
    have hi : I.ideal V = ⊤ := by
      let : Algebra Γ(X, U.1) Γ(X, V.1) :=
        (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
      let : IsLocalization.Away s Γ(X, V.1) := U.2.isLocalization_basicOpen s
      have hs' : (algebraMap Γ(X, U.1) Γ(X, V.1) s) ∈ I.ideal V :=
        I.map_ideal_basicOpen U s ▸ Ideal.mem_map_of_mem _ hs
      exact Ideal.eq_top_of_isUnit_mem _ hs' (IsLocalization.Away.algebraMap_isUnit s)
    exact ⟨V, hsx, 1, isRegular_one, hi.trans Ideal.span_singleton_one.symm⟩

theorem witnessCompactExceptionalHasRegularPrincipalImageIdeals :
    Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals
      (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).subschemeι := by
  intro x
  let I := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
  obtain ⟨U,hU,t,ht,hI⟩ := witnessCompactExceptionalIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD x
  refine ⟨U,hU,t,ht,?_⟩
  change RingHom.ker (I.subschemeι.app U.1).hom = Ideal.span {t}
  rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]
  exact hI

/-- The actual invertible ideal sheaf of the reduced exceptional divisor. -/
def witnessCompactExceptionalIdealLineBundle :
    OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.SchemeIdealModule.BundleCycles.SchemeLineBundle
      (M h₀ h₁ hA hdet D hD).globalModel :=
  Cartier.IdealBundle.Cycles.cartierIdealLineBundle
    (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).subschemeι
    (witnessCompactExceptionalHasRegularPrincipalImageIdeals h₀ h₁ hA hdet D hD)

#print axioms witnessCompactExceptionalIdeal_locallyRegularPrincipal
#print axioms witnessCompactExceptionalIdealLineBundle

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
