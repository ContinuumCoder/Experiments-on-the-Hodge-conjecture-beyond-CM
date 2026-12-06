import MumfordUpstream.AffineEtaleRegularPrincipal
import MumfordUpstream.CubicWitnessStrictNewtonLocal
import MumfordUpstream.CubicWitnessCenterComplexPoints
import MumfordUpstream.CubicWitnessStrictOutside
import Mumford.CubicNativeNewtonStrictLogChart
import MumfordUpstream.CubicWitnessAxisChart
import OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle
import OAI.AlgebraicGeometry.Resolution.Blowups.Blowup.Cover

/-! On the actual compact modification, the strict cubic has regular
principal equations near the two exceptional fibres. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open CubicAlgebraicDivisorCharts CubicAlgebraicDivisorOverlap CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev cubic := cubicDivisorToAmbient witnessCoefficients

local instance : IsClosedImmersion (J h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

private theorem kernel_comap_of_pullback {T Z X Y : Scheme.{0}} {i : Z ⟶ Y}
    [IsClosedImmersion i] {v : T ⟶ X} {u : T ⟶ Z} {f : X ⟶ Y}
    (H : IsPullback v u f i) : i.ker.comap f = v.ker := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i f, ← H.isoPullback_inv_fst,
    Scheme.Hom.ker_comp_of_isIso]

private theorem originalCubicIdeal_locallyRegularPrincipal (x : cubicAmbientScheme) :
    ∃ U : cubicAmbientScheme.affineOpens, x ∈ U.1 ∧
      ∃ g : Γ(cubicAmbientScheme, U.1), IsRegular g ∧ cubic.ker.ideal U = Ideal.span {g} := by
  have hx : x ∈ finiteOpen ⊔ infinityOpen := baseOpens_cover.symm ▸ (show x ∈ (⊤ : cubicAmbientScheme.Opens) from trivial)
  have hcover : ∃ j, x ∈ (chartImmersion j).opensRange := hx.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨j,y,rfl⟩ := hcover
  let F := cubicChartForm witnessCoefficients j
  obtain ⟨U,hy,g,hg,hK⟩ := cubicChartImmersion_regularPrincipal F (cubicChartForm_ne_zero witnessCoefficients j) y
  apply regularPrincipalIdeal_transport_openImmersion cubic.ker (chartImmersion j) U hy g hg
  rw [kernel_comap_of_pullback (divisorChart_isPullback witnessCoefficients j).flip,
    Scheme.Hom.ker_apply]
  exact hK

theorem witnessStrictIdeal_locallyRegularPrincipal_at_center
    (j : Fin 2) (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (hForm : witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)
    (x : (M h₀ h₁ hA hdet D hD).globalModel)
    (hx : (M h₀ h₁ hA hdet D hD).toBase x = witnessFiniteAffineEmbedding (witnessFinitePoint j)) :
    let X := (M h₀ h₁ hA hdet D hD).globalModel
    let I := (J h₀ h₁ hA hdet D hD).ker
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ g : Γ(X, U.1), IsRegular g ∧ I.ideal U = Ideal.span {g} := by
  let m := M h₀ h₁ hA hdet D hD
  let X := m.globalModel
  let I := (J h₀ h₁ hA hdet D hD).ker
  let : IsProper m.toBase := witnessCompactModification_proper h₀ h₁ hA hdet D hD
  let : IsLocallyNoetherian cubicAmbientScheme := LocallyOfFiniteType.isLocallyNoetherian cubicAmbientToComplex
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian m.toBase
  obtain ⟨d,a,b,ha,hb,hf,hg,hJ,p,_,hp₁⟩ := witnessCompactModification_commonNewton_etale h₀ h₁ hA hdet D j hD
  let B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d
  let f₀ := witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d
  let g₀ := witnessOriginalEtaleMap h₀ h₁ hA hdet D j d
  let gSpec : Spec (.of B) ⟶ ambientNewtonSpace := Spec.map (CommRingCat.ofHom g₀)
  let y₀ : ↥(Spec (.of B)) := Spec.map (CommRingCat.ofHom p) witnessComplexBasePoint
  have hy₀ : (gSpec ≫ witnessFiniteAffineEmbedding) y₀ = m.toBase x := by
    have hEq : Spec.map (CommRingCat.ofHom p) ≫ gSpec =
        Spec.map (CommRingCat.ofHom (eval (actualFramedCenter (witnessRows ℂ) 8 j))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hp₁]
    change witnessFiniteAffineEmbedding ((Spec.map (CommRingCat.ofHom p) ≫ gSpec) witnessComplexBasePoint) = _
    rw [hEq]
    exact hx.symm
  obtain ⟨y,hy,_⟩ := Scheme.exists_preimage_of_isPullback ha x y₀ hy₀.symm
  let : Etale gSpec := hg
  let : Etale a := MorphismProperty.of_isPullback ha.flip
    (inferInstanceAs (Etale (gSpec ≫ witnessFiniteAffineEmbedding)))
  let : Etale b := MorphismProperty.of_isPullback hb.flip hf
  let π := ReesGrading.Construction.affineBlowupToSpec (ampleMonomialIdeal.map f₀)
  obtain ⟨k,S,e,v,he,hyE,hv,_,hK⟩ := witnessStrictNewtonLocal h₀ h₁ hA hdet D hD
    j d π a b hJ ha.w hb.w κ δ f hκ ht G hG hForm y
  obtain ⟨z,hz⟩ := hyE
  let : IsOpenImmersion e := he
  let : Etale (Spec.map v) := hv
  let : Algebra P S := v.hom.toAlgebra
  let : Module.Flat P S := RingHom.flat_algebraMap_iff.mp
    ((HasRingHomProperty.Spec_iff (P := @Flat) (φ := v)).mp inferInstance)
  let g := strictPolynomial k (normalizedLocalPolynomial κ δ f + G)
  have hreg : IsRegular (v.hom g) := Mumford.isRegular_algebraMap_of_flat
    (normalizedStrictEquation_isRegular κ δ f hκ ht G hG k)
  have hEq : I.comap (e ≫ a) = (hypersurfaceInAmbient (v.hom g)).ker := by
    rw [hK, hForm]
    change ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))).ker.comap
      (Spec.map (CommRingCat.ofHom (algebraMap P S)))) = _
    rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap, Ideal.map_span, Set.image_singleton]
    rfl
  have hC : a ≫ m.toBase = (π ≫ gSpec) ≫ m.baseInclusion := ha.w.trans (Category.assoc _ _ _).symm
  let a' := m.local_isPullback.lift a (π ≫ gSpec) hC
  have ha' : a' ≫ m.localInclusion = a := m.local_isPullback.lift_fst _ _ _
  have hPb : IsPullback (𝟙 _) a' a m.localInclusion :=
    IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp a).trans ha'.symm⟩
  let : Etale a' := MorphismProperty.of_isPullback hPb (inferInstanceAs (Etale a))
  let A := witnessAffineCenterUnion h₀ h₁ hA hdet D
  have hA₀ : A ≠ ⊥ := by
    intro h
    let η : Spec (.of NewtonAmbientRing) := ⟨⊥, Ideal.isPrime_bot⟩
    have hη : η ∈ PrimeSpectrum.zeroLocus (A : Set NewtonAmbientRing) := by
      change A ≤ η.asIdeal
      rw [h]
    change η ∈ PrimeSpectrum.zeroLocus (witnessAffineCenterUnion h₀ h₁ hA hdet D : Set NewtonAmbientRing) at hη
    rw [witnessAffineCenterUnion_zeroLocus h₀ h₁ hA hdet D hD] at hη
    obtain ⟨c,hc⟩ := hη
    have hX : MvPolynomial.X (4 : Fin 5) ∈ (witnessFinitePoint c).asIdeal := by
      change eval (actualFramedCenter (witnessRows ℂ) 8 c) (MvPolynomial.X (4 : Fin 5)) = 0
      rw [eval_X]
      fin_cases c <;> rfl
    rw [hc] at hX
    exact X_ne_zero (4 : Fin 5) hX
  let : IsIntegral m.localModel := Blowup.Cover.Construction.affineBlowup_integral A hA₀
  let : IsLocallyNoetherian m.localModel := isLocallyNoetherian_of_isOpenImmersion m.localInclusion
  have hEq' : (I.comap m.localInclusion).comap (e ≫ a') =
      (hypersurfaceInAmbient (v.hom g)).ker := by
    rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, ha']
    exact hEq
  obtain ⟨U,hU,t,ht,hT⟩ := regularPrincipalIdeal_of_affineEtale (I.comap m.localInclusion) (e ≫ a') z
    (v.hom g) hreg hEq'
  obtain ⟨V,hV,t',ht',hT'⟩ := regularPrincipalIdeal_transport_openImmersion I m.localInclusion U hU t ht hT
  refine ⟨V,?_,t',ht',hT'⟩
  change ((e ≫ a') ≫ m.localInclusion) z ∈ V.1 at hV
  rwa [Category.assoc, ha', Scheme.Hom.comp_apply, hz, hy] at hV

theorem witnessStrictIdeal_locallyRegularPrincipal_off_centers
    (x : (M h₀ h₁ hA hdet D hD).globalModel)
    (hx : (M h₀ h₁ hA hdet D hD).toBase x ∉ witnessCompactPoints) :
    let X := (M h₀ h₁ hA hdet D hD).globalModel
    let I := (J h₀ h₁ hA hdet D hD).ker
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ g : Γ(X, U.1), IsRegular g ∧ I.ideal U = Ideal.span {g} := by
  let m := M h₀ h₁ hA hdet D hD
  let I := (J h₀ h₁ hA hdet D hD).ker
  have hx' : x ∈ m.outsideInclusion.opensRange := by
    rw [← m.outsideInclusion_preimage, m.outside.opensRange_ι]
    exact hx
  obtain ⟨y,rfl⟩ := hx'
  obtain ⟨U,hU,g,hg,hI⟩ := originalCubicIdeal_locallyRegularPrincipal (m.outside.ι y)
  obtain ⟨V,hV,g',hg',hI'⟩ := regularPrincipalIdeal_comap_openImmersion cubic.ker m.outside.ι y hU g hg hI
  obtain ⟨q,H⟩ := witnessStrictOutside_isPullback h₀ h₁ hA hdet D hD
  have hP : I.comap m.outsideInclusion = cubic.ker.comap m.outside.ι := by
    rw [kernel_comap_of_pullback H.flip, kernel_comap_of_pullback (IsPullback.of_hasPullback m.outside.ι cubic)]
  exact regularPrincipalIdeal_transport_openImmersion I m.outsideInclusion V hV g' hg' (hP.symm ▸ hI')

/-- The witness corrections at the two centers give an effective
Cartier strict transform over the entire compact modification. -/
theorem witnessStrictIdeal_locallyRegularPrincipal
    (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
      κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
      witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)
    (x : (M h₀ h₁ hA hdet D hD).globalModel) :
    let X := (M h₀ h₁ hA hdet D hD).globalModel
    let I := (J h₀ h₁ hA hdet D hD).ker
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ g : Γ(X, U.1), IsRegular g ∧ I.ideal U = Ideal.span {g} := by
  by_cases hx : (M h₀ h₁ hA hdet D hD).toBase x ∈ witnessCompactPoints
  · obtain ⟨j,hx⟩ := hx
    obtain ⟨κ,δ,f,G,hκ,ht,hG,hN⟩ := hForm j
    exact witnessStrictIdeal_locallyRegularPrincipal_at_center h₀ h₁ hA hdet D hD j κ δ f hκ ht G hG hN x hx.symm
  · exact witnessStrictIdeal_locallyRegularPrincipal_off_centers h₀ h₁ hA hdet D hD x hx

omit h₀ h₁ hA hdet D hD in
theorem exists_witnessStrictCartier :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
      (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2),
      Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (J h₀ h₁ hA hdet D hD) := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := witness_complex_mem_configurationNewtonOpen
  let H := checkedFaceCoefficients ℂ
  have hData (j : Fin 2) : ∃ (E : Fin 4 → BranchPolynomial ℂ) (G : MvPolynomial NewtonVariable ℂ),
      (∀ i, (E i).IsHomogeneous 2) ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
      MvPolynomial.X NewtonVariable.z ^ 2 + rename branchToNewton
        (branchCorrection E (actualFramedBranchEquation (witnessRows ℂ) 8 h₀ h₁ hA hdet j)) =
        normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G := by
    obtain ⟨E,G,_,hE,hG,hForm⟩ := actualFramedEquation_normalForm_on_open (witnessRows ℂ) 8 h₀ h₁ hA hdet hOpen j
    rw [witness_complex_checkedFace_eq h₀ h₁ hA hdet] at hForm
    exact ⟨E,G,hE,hG,hForm⟩
  choose D G hD hG hF using hData
  refine ⟨h₀,h₁,hA,hdet,D,hD,?_⟩
  intro x
  have hAll (j : Fin 2) := H.quarticFaceTests_of_certificate_ne_zero (checkedFaceCoefficients_certificate_ne_zero ℂ) j
  obtain ⟨U,hU,g,hg,hK⟩ := witnessStrictIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD
    (fun j => ⟨H.cubic j,H.constant j,H.quartic j,G j,(hAll j).1,(hAll j).2,hG j,hF j⟩) x
  refine ⟨U,hU,g,hg,?_⟩
  rw [← Scheme.Hom.ker_apply]
  exact hK

#print axioms witnessStrictIdeal_locallyRegularPrincipal_at_center
#print axioms witnessStrictIdeal_locallyRegularPrincipal_off_centers
#print axioms witnessStrictIdeal_locallyRegularPrincipal
#print axioms exists_witnessStrictCartier

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
