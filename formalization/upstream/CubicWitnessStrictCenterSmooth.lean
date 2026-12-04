import MumfordUpstream.CubicWitnessStrictSmoothStructure
import MumfordUpstream.CubicWitnessCommonComplexBase
import MumfordUpstream.CubicWitnessCommonFibrePoints
import MumfordUpstream.CubicWitnessNewtonFibreSmooth
import MumfordUpstream.EtaleClosedPullbackSmoothLocus
import MumfordUpstream.CubicWitnessAxisChart

/-! Smoothness over the two singular points of the original compact
cubic, checked on the actual common étale modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicFormsModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev X := witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD
private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev μ := (M h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex
private abbrev ν := Spec.map (CommRingCat.ofHom (algebraMap ℂ P))

private theorem mem_strictSmoothLocus_of_newtonChart
    {T : Scheme.{0}} (a : T ⟶ (M h₀ h₁ hA hdet D hD).globalModel)
    (b : T ⟶ Spec (.of P)) [Etale a] [Etale b]
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (k : Fin 29)
    (hK : (J h₀ h₁ hA hdet D hD).ker.comap a =
      (hypersurfaceInAmbient (strictPolynomial k (normalizedLocalPolynomial κ δ f + G))).ker.comap b)
    (hS : a ≫ μ h₀ h₁ hA hdet D hD = b ≫ ν)
    (z : Spec (.of ℂ) ⟶ T) (w : Spec (.of ℂ) ⟶ X h₀ h₁ hA hdet D hD)
    (hw : w ≫ witnessStrictStructure h₀ h₁ hA hdet D hD = 𝟙 _)
    (hW : z ≫ a = w ≫ J h₀ h₁ hA hdet D hD)
    (hz : z ≫ b ≫ witnessNewtonPolynomialChart k ≫ witnessNewtonToAmbient =
      Spec.map (CommRingCat.ofHom (eval (0 : Fin 5 → ℂ)))) :
    w (IsLocalRing.closedPoint ℂ) ∈ (witnessStrictStructure h₀ h₁ hA hdet D hD).smoothLocus := by
  let p := strictPolynomial k (normalizedLocalPolynomial κ δ f + G)
  let i₀ := J h₀ h₁ hA hdet D hD
  let p₀ := μ h₀ h₁ hA hdet D hD
  let i₁ := hypersurfaceInAmbient p
  let : IsClosedImmersion i₀ :=
    inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
  let : IsClosedImmersion i₁ :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {p})))
      Ideal.Quotient.mk_surjective
  let : LocallyOfFiniteType (i₀ ≫ p₀) :=
    inferInstanceAs (LocallyOfFiniteType (witnessStrictStructure h₀ h₁ hA hdet D hD))
  have hν : i₁ ≫ ν = complexHypersurfaceStructure p := hypersurfaceInAmbient_structure p
  let : LocallyOfFiniteType (i₁ ≫ ν) := hν.symm ▸ inferInstance
  obtain ⟨q, _, hq, hBase, hCmp⟩ := smoothLocus_of_equal_closed_pullback a b i₀ i₁ p₀ ν hK hS
  let s := pullback.lift z w hW
  have hs₀ : s ≫ pullback.fst a i₀ = z := pullback.lift_fst _ _ _
  have hs₁ : s ≫ pullback.snd a i₀ = w := pullback.lift_snd _ _ _
  have hq₀ : (s ≫ q) ≫ complexHypersurfaceStructure p = 𝟙 _ := by
    rw [← hν, Category.assoc, hBase, ← Category.assoc s, hs₁]
    exact hw
  have hSq : (s ≫ q) ≫ i₁ = z ≫ b := by
    rw [Category.assoc, hq, ← Category.assoc, hs₀]
  have hq₁ : (s ≫ q) ≫ i₁ ≫ witnessNewtonPolynomialChart k ≫ witnessNewtonToAmbient =
      Spec.map (CommRingCat.ofHom (eval (0 : Fin 5 → ℂ))) := by
    rw [← Category.assoc (s ≫ q), hSq, Category.assoc]
    exact hz
  have hs := mem_newtonStrictSmoothLocus_of_specPoint κ δ f hκ ht G hG k (s ≫ q) hq₀ hq₁
  have hsN : q (s (IsLocalRing.closedPoint ℂ)) ∈ (i₁ ≫ ν).smoothLocus := by
    simpa only [hν, Scheme.Hom.comp_apply] using hs
  have hs' := (hCmp (s (IsLocalRing.closedPoint ℂ))).mpr hsN
  change (s ≫ pullback.snd a i₀) (IsLocalRing.closedPoint ℂ) ∈ (i₀ ≫ p₀).smoothLocus at hs'
  rwa [hs₁] at hs'

theorem witnessStrictSmoothLocus_at_center
    (j : Fin 2) (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (hForm : witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)
    (w : Spec (.of ℂ) ⟶ X h₀ h₁ hA hdet D hD)
    (hw : w ≫ witnessStrictStructure h₀ h₁ hA hdet D hD = 𝟙 _)
    (hc : (w ≫ J h₀ h₁ hA hdet D hD) ≫ (M h₀ h₁ hA hdet D hD).toBase =
      Spec.map (CommRingCat.ofHom (eval (actualFramedCenter (witnessRows ℂ) 8 j))) ≫ witnessFiniteAffineEmbedding) :
    w (IsLocalRing.closedPoint ℂ) ∈ (witnessStrictStructure h₀ h₁ hA hdet D hD).smoothLocus := by
  obtain ⟨d, a, b, ha, hb, hf, hg, hI, p, hp₀, hp₁⟩ :=
    witnessCompactModification_commonNewton_etale h₀ h₁ hA hdet D j hD
  let gMap : CommRingCat.of NewtonAmbientRing ⟶
      CommRingCat.of (WitnessCommonCenterRing h₀ h₁ hA hdet D j d) :=
    CommRingCat.ofHom (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d)
  let : Etale (Spec.map gMap) := hg
  have hG' : Etale (Spec.map gMap ≫ witnessFiniteAffineEmbedding) := inferInstance
  let : Etale a := MorphismProperty.of_isPullback ha.flip hG'
  let : Etale b := MorphismProperty.of_isPullback hb.flip hf
  obtain ⟨y, hy, _, hOrigin⟩ := witnessCommonNewton_liftComplexFibre h₀ h₁ hA hdet D hD j d
    a b _ ha hb.w p hp₀ hp₁ _ hc
  obtain ⟨k, S, e, v, hE, hyE, hv, hvb, hK⟩ := witnessStrictNewtonLocal h₀ h₁ hA hdet D hD
    j d _ a b hI ha.w hb.w κ δ f hκ ht G hG hForm (y (IsLocalRing.closedPoint ℂ))
  let : IsOpenImmersion e := hE
  let : Etale (Spec.map v) := hv
  have hRange : Set.range y ⊆ Set.range e := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
    exact hyE
  let z := IsOpenImmersion.lift e y hRange
  have hz : z ≫ e = y := IsOpenImmersion.lift_fac e y hRange
  let c := Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing))
  have hBases : a ≫ μ h₀ h₁ hA hdet D hD = b ≫ witnessNewtonToAmbient ≫ c := by
    change a ≫ (M h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex = _
    rw [← Category.assoc a, ha.w, Category.assoc, Category.assoc, witnessCommonBaseStructure_eq h₀ h₁ hA hdet D j d]
    have hEq := congrArg (· ≫ c) hb.w.symm
    simpa only [Category.assoc] using hEq
  have hS : (e ≫ a) ≫ μ h₀ h₁ hA hdet D hD = Spec.map v ≫ ν := by
    calc
      (e ≫ a) ≫ μ h₀ h₁ hA hdet D hD = e ≫ (a ≫ μ h₀ h₁ hA hdet D hD) := Category.assoc _ _ _
      _ = e ≫ (b ≫ witnessNewtonToAmbient ≫ c) := congrArg (e ≫ ·) hBases
      _ = (Spec.map v ≫ witnessNewtonPolynomialChart k) ≫ witnessNewtonToAmbient ≫ c := by
        rw [← Category.assoc e b, hvb]
      _ = Spec.map v ≫ ((witnessNewtonPolynomialChart k ≫ witnessNewtonToAmbient) ≫ c) := by
        simp only [Category.assoc]
      _ = _ := by rw [witnessNewtonPolynomialChart_structure]
  have hW : z ≫ (e ≫ a) = w ≫ J h₀ h₁ hA hdet D hD := by
    rw [← Category.assoc, hz, hy]
  have hZ : z ≫ Spec.map v ≫ witnessNewtonPolynomialChart k ≫ witnessNewtonToAmbient =
      Spec.map (CommRingCat.ofHom (eval (0 : Fin 5 → ℂ))) := by
    rw [← Category.assoc (Spec.map v), ← hvb, ← Category.assoc z, ← Category.assoc z, hz]
    exact hOrigin
  rw [hForm] at hK
  exact mem_strictSmoothLocus_of_newtonChart h₀ h₁ hA hdet D hD (e ≫ a) (Spec.map v)
    κ δ f hκ ht G hG k hK hS z w hw hW hZ

theorem witnessStrictSmoothLocus_at_center_point
    (j : Fin 2) (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (hForm : witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)
    (w : Spec (.of ℂ) ⟶ X h₀ h₁ hA hdet D hD)
    (hw : w ≫ witnessStrictStructure h₀ h₁ hA hdet D hD = 𝟙 _)
    (hc : ((w ≫ J h₀ h₁ hA hdet D hD) ≫ (M h₀ h₁ hA hdet D hD).toBase) (IsLocalRing.closedPoint ℂ) =
      witnessFiniteAffineEmbedding (witnessFinitePoint j)) :
    w (IsLocalRing.closedPoint ℂ) ∈ (witnessStrictStructure h₀ h₁ hA hdet D hD).smoothLocus := by
  apply witnessStrictSmoothLocus_at_center h₀ h₁ hA hdet D hD j κ δ f hκ ht G hG hForm w hw
  refine witnessCompactCenter_specPoint_eq j _ ?_ hc
  rw [Category.assoc, Category.assoc]
  exact hw

omit h₀ h₁ hA hdet D hD in
/-- The certified Newton corrections give one compact strict divisor
which is smooth over both exceptional fibres. -/
theorem exists_witnessStrictSmooth_over_centers :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
      (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2),
      ∀ (w : Spec (.of ℂ) ⟶ X h₀ h₁ hA hdet D hD),
        w ≫ witnessStrictStructure h₀ h₁ hA hdet D hD = 𝟙 _ →
        ((w ≫ J h₀ h₁ hA hdet D hD) ≫ (M h₀ h₁ hA hdet D hD).toBase) (IsLocalRing.closedPoint ℂ) ∈
          witnessCompactPoints →
        w (IsLocalRing.closedPoint ℂ) ∈ (witnessStrictStructure h₀ h₁ hA hdet D hD).smoothLocus := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := witness_complex_mem_configurationNewtonOpen
  let H := checkedFaceCoefficients ℂ
  have hData (j : Fin 2) : ∃ (E : Fin 4 → BranchPolynomial ℂ) (G : MvPolynomial NewtonVariable ℂ),
      (∀ i, (E i).IsHomogeneous 2) ∧
      (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
      MvPolynomial.X NewtonVariable.z ^ 2 + rename branchToNewton
        (branchCorrection E (actualFramedBranchEquation (witnessRows ℂ) 8 h₀ h₁ hA hdet j)) =
        normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G := by
    obtain ⟨E,G,_,hE,hG,hForm⟩ := actualFramedEquation_normalForm_on_open
      (witnessRows ℂ) 8 h₀ h₁ hA hdet hOpen j
    rw [witness_complex_checkedFace_eq h₀ h₁ hA hdet] at hForm
    exact ⟨E, G, hE, hG, hForm⟩
  choose D G hD hG hForm using hData
  refine ⟨h₀,h₁,hA,hdet,D,hD,?_⟩
  intro w hw hC
  obtain ⟨j, hj⟩ := hC
  obtain ⟨hκ,ht⟩ := H.quarticFaceTests_of_certificate_ne_zero (checkedFaceCoefficients_certificate_ne_zero ℂ) j
  exact witnessStrictSmoothLocus_at_center_point h₀ h₁ hA hdet D hD j
    (H.cubic j) (H.constant j) (H.quartic j) hκ ht (G j) (hG j) (hForm j) w hw hj.symm

#print axioms witnessStrictSmoothLocus_at_center
#print axioms witnessStrictSmoothLocus_at_center_point
#print axioms exists_witnessStrictSmooth_over_centers

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
