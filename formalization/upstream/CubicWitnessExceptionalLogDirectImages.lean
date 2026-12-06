import MumfordUpstream.AffineCoverDirectImageComparison
import MumfordUpstream.AlgebraicCartierLogQuasicoherent
import MumfordUpstream.CubicNewtonLogFlatVanishing
import MumfordUpstream.CubicWitnessGlobalLogForms
import MumfordUpstream.CubicWitnessCommonModification
import MumfordUpstream.CubicWitnessCommonReducedBoundary
import MumfordUpstream.CubicWitnessCommonComplexBase
import MumfordUpstream.CubicWitnessModificationOutsideIso
import MumfordUpstream.CubicWitnessModificationSmooth
import MumfordUpstream.CubicAmbientScrollPresentation
import MumfordUpstream.CubicWitnessCommonStrictIdeal

/-! The low-degree direct-image calculation on the compact ambient
reduces to the Newton calculation via the two pointed étale charts. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open MumfordUpstream.AffineCoverDirectImageComparison
open MumfordUpstream.HigherDirectImageFaithfullyFlatLocal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7800000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev m := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev X := (m h₀ h₁ hA hdet D hD).globalModel
private abbrev π := (m h₀ h₁ hA hdet D hD).toBase
private abbrev L (q : ℕ) := witnessCompactExceptionalLogForms h₀ h₁ hA hdet D hD q
private abbrev C (q : ℕ) := ComparisonChart (π := π h₀ h₁ hA hdet D hD)
  (π' := witnessNewtonToAmbient) (L h₀ h₁ hA hdet D hD q) (newtonExceptionalLogForms q)
private abbrev s := Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing))

theorem witnessCompactExceptionalLogForms_isQuasicoherent (q : ℕ) :
    (L h₀ h₁ hA hdet D hD q).IsQuasicoherent := by
  let Z : Over complexBase := Over.mk (π h₀ h₁ hA hdet D hD ≫ cubicAmbientToComplex)
  let : Smooth Z.hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  exact cartierLogModule_isQuasicoherent Z _ q (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD)

/-- Pointedness needed to cover precisely the two exceptional centers. -/
theorem witnessFinitePoint_mem_compRange {B : CommRingCat.{0}}
    (g : CommRingCat.of NewtonAmbientRing ⟶ B) (j : Fin 2) (p : B ⟶ CommRingCat.of ℂ)
    (hp : g ≫ p = CommRingCat.ofHom (eval (actualFramedCenter (witnessRows ℂ) 8 j))) :
    witnessFiniteAffineEmbedding (witnessFinitePoint j) ∈
      Set.range (Spec.map g ≫ witnessFiniteAffineEmbedding) := by
  let v := IsLocalRing.closedPoint ℂ
  let x := Spec.map p v
  refine ⟨x,?_⟩
  change witnessFiniteAffineEmbedding ((Spec.map p ≫ Spec.map g) v) = _
  apply congrArg witnessFiniteAffineEmbedding
  rw [← Spec.map_comp, hp]
  apply PrimeSpectrum.ext
  change Ideal.comap (eval (actualFramedCenter (witnessRows ℂ) 8 j)) (IsLocalRing.maximalIdeal ℂ) = _
  rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
  rfl

/-- Convert the two pointed comparisons of the actual logarithmic
modules into a global direct-image vanishing. -/
theorem witnessCompactExceptionalLog_higherDirectImage_of_charts (q n : ℕ)
    (hc : ∀ j : Fin 2, ∃ c : C h₀ h₁ hA hdet D hD q,
      witnessFiniteAffineEmbedding (witnessFinitePoint j) ∈ c.imageOpen)
    (hz : ∀ ⦃T Y : Scheme.{0}⦄ [IsAffine T] (g : T ⟶ ambientNewtonSpace) [Flat g]
      (a : Y ⟶ witnessNewtonScheme) (ρ : Y ⟶ T), IsPullback a ρ witnessNewtonToAmbient g →
      schemeHZero ((Scheme.Modules.pullback a).obj (newtonExceptionalLogForms q)) (n+1)) :
    IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat (π h₀ h₁ hA hdet D hD).base).rightDerived (n+1)).obj
      ((SheafOfModules.toSheaf (X h₀ h₁ hA hdet D hD).ringCatSheaf).obj (L h₀ h₁ hA hdet D hD q))) := by
  choose c hc' using hc
  let : IsIso (π h₀ h₁ hA hdet D hD ∣_ witnessModelOutside) :=
    witnessCompactModification_isIso_outside h₀ h₁ hA hdet D hD
  let : (L h₀ h₁ hA hdet D hD q).IsQuasicoherent :=
    witnessCompactExceptionalLogForms_isQuasicoherent h₀ h₁ hA hdet D hD q
  let : cubicAmbientScheme.IsSeparated := ⟨by
    let : IsProper cubicAmbientToComplex :=
      (Classical.choice CubicAmbientScroll.cubicAmbient_projectivePresentation).isProper
    rw [← terminal.comp_from cubicAmbientToComplex]
    infer_instance⟩
  let : (X h₀ h₁ hA hdet D hD).IsSeparated := ⟨by
    rw [← terminal.comp_from (π h₀ h₁ hA hdet D hD)]
    infer_instance⟩
  apply higherDirectImage_isZero_of_comparisonCover (L h₀ h₁ hA hdet D hD q) _ n c witnessModelOutside _ hz
  intro x
  by_cases hx : x ∈ witnessCompactPoints
  · obtain ⟨j,rfl⟩ := hx
    exact Or.inr ⟨j,hc' j⟩
  · exact Or.inl hx

/-- The comparison of the coefficient modules is the only ingredient
needed in addition to the actual pointed Cartesian squares. -/
def WitnessNewtonLogCompatibility (q : ℕ) : Prop :=
  ∀ {Y : Scheme.{0}} {a : Y ⟶ X h₀ h₁ hA hdet D hD} {b : Y ⟶ witnessNewtonScheme},
    Etale a → Etale b →
    a ≫ (π h₀ h₁ hA hdet D hD ≫ cubicAmbientToComplex) = b ≫ (witnessNewtonToAmbient ≫ s) →
    (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).comap a = newtonExceptionalIdeal.comap b →
    Nonempty ((Scheme.Modules.pullback a).obj (L h₀ h₁ hA hdet D hD q) ≅
      (Scheme.Modules.pullback b).obj (newtonExceptionalLogForms q))

structure PointedNewtonChart (j : Fin 2) where
  T : Scheme.{0}
  Y : Scheme.{0}
  g : T ⟶ cubicAmbientScheme
  f : T ⟶ ambientNewtonSpace
  a : Y ⟶ X h₀ h₁ hA hdet D hD
  b : Y ⟶ witnessNewtonScheme
  p : Y ⟶ T
  affine : IsAffine T
  g_etale : Etale g
  f_etale : Etale f
  left : IsPullback a p (π h₀ h₁ hA hdet D hD) g
  right : IsPullback b p witnessNewtonToAmbient f
  base_agrees : g ≫ cubicAmbientToComplex = f ≫ s
  boundary_agrees :
    (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).comap a = newtonExceptionalIdeal.comap b
  strict_agrees :
    (∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
      κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
      witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G) →
    (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD).ker.comap a =
      (newtonStrictIdeal (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j)).comap b
  contains_center : witnessFiniteAffineEmbedding (witnessFinitePoint j) ∈ Set.range g

theorem exists_pointedNewtonChart (j : Fin 2) :
    Nonempty (PointedNewtonChart h₀ h₁ hA hdet D hD j) := by
  obtain ⟨d,a,b,ha,hb,hf,hg,hI,p,_,hp⟩ := witnessCompactModification_commonNewton_etale h₀ h₁ hA hdet D j hD
  let B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d
  let g : NewtonAmbientRing →+* B := witnessOriginalEtaleMap h₀ h₁ hA hdet D j d
  let f : NewtonAmbientRing →+* B := witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d
  let G : CommRingCat.of NewtonAmbientRing ⟶ CommRingCat.of B := CommRingCat.ofHom g
  let F : CommRingCat.of NewtonAmbientRing ⟶ CommRingCat.of B := CommRingCat.ofHom f
  let qBase := ReesGrading.Construction.affineBlowupToSpec (ampleMonomialIdeal.map f)
  let g₀ := Spec.map G ≫ witnessFiniteAffineEmbedding
  let f₀ := Spec.map F
  let : Etale (Spec.map G) := hg
  have hg₀ : Etale g₀ := inferInstanceAs (Etale (Spec.map G ≫ witnessFiniteAffineEmbedding))
  let p₀ : CommRingCat.of B ⟶ CommRingCat.of ℂ := CommRingCat.ofHom p
  have hPoint : G ≫ p₀ = CommRingCat.ofHom (eval (actualFramedCenter (witnessRows ℂ) 8 j)) := by
    apply CommRingCat.hom_ext
    exact hp
  have hx : witnessFiniteAffineEmbedding (witnessFinitePoint j) ∈ Set.range g₀ :=
    witnessFinitePoint_mem_compRange G j p₀ hPoint
  have hBase : g₀ ≫ cubicAmbientToComplex = f₀ ≫ s := by
    exact (Category.assoc _ _ _).trans (witnessCommonBaseStructure_eq h₀ h₁ hA hdet D j d)
  have hE : (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).comap a = newtonExceptionalIdeal.comap b :=
    commonNewton_reducedBoundary_comap_eq h₀ h₁ hA hdet D hD (B := B) f g
      (by exact hI) qBase a b (by exact hf) (by exact hg) (by exact ha) (by exact hb)
  let : Etale a := MorphismProperty.of_isPullback ha.flip hg₀
  let : Etale b := MorphismProperty.of_isPullback hb.flip hf
  refine ⟨⟨Spec (.of B),_,g₀,f₀,a,b,qBase,inferInstance,hg₀,hf,ha,hb,hBase,hE,?_,hx⟩⟩
  rintro ⟨κ,δ,f',G',hκ,hFace,hG',hForm⟩
  exact witnessStrictNewton_comap_eq h₀ h₁ hA hdet D hD j d qBase a b hI ha.w hb.w
    κ δ f' hκ hFace G' hG' hForm

theorem witnessCompactNewtonLog_comparisonCharts (q : ℕ)
    (h : WitnessNewtonLogCompatibility h₀ h₁ hA hdet D hD q) :
    ∀ j : Fin 2, ∃ c : C h₀ h₁ hA hdet D hD q,
      witnessFiniteAffineEmbedding (witnessFinitePoint j) ∈ c.imageOpen := by
  intro j
  obtain ⟨⟨T,Y,g,f,a,b,p,hT,hg,hf,ha,hb,hBase,hE,_,hx⟩⟩ := exists_pointedNewtonChart h₀ h₁ hA hdet D hD j
  let : Etale g := hg
  let : Etale f := hf
  have hAB : a ≫ (π h₀ h₁ hA hdet D hD ≫ cubicAmbientToComplex) =
      b ≫ (witnessNewtonToAmbient ≫ s) := by
    rw [← Category.assoc, ha.w, Category.assoc, hBase,
      ← Category.assoc, ← hb.w, Category.assoc]
  obtain ⟨coeff⟩ := h (MorphismProperty.of_isPullback ha.flip hg)
    (MorphismProperty.of_isPullback hb.flip hf) hAB hE
  exact ⟨⟨T,Y,g,f,a,b,p,hT,inferInstance,inferInstance,g.isOpenMap,ha,hb,coeff⟩,hx⟩

private abbrev R (q n : ℕ) :=
  ((TopCat.Sheaf.pushforward AddCommGrpCat (π h₀ h₁ hA hdet D hD).base).rightDerived n).obj
      ((SheafOfModules.toSheaf (X h₀ h₁ hA hdet D hD).ringCatSheaf).obj (L h₀ h₁ hA hdet D hD q))

theorem witnessCompactExceptionalLog_lowDirectImages
    (h₄ : WitnessNewtonLogCompatibility h₀ h₁ hA hdet D hD 4)
    (h₅ : WitnessNewtonLogCompatibility h₀ h₁ hA hdet D hD 5) :
    (∀ k : ℕ, 0 < k → k ≤ 2 → IsZero (R h₀ h₁ hA hdet D hD 4 k)) ∧
      IsZero (R h₀ h₁ hA hdet D hD 5 1) := by
  have h₄' := witnessCompactNewtonLog_comparisonCharts h₀ h₁ hA hdet D hD 4 h₄
  have h₅' := witnessCompactNewtonLog_comparisonCharts h₀ h₁ hA hdet D hD 5 h₅
  constructor
  · intro k hk hle
    have hs : k = 1 ∨ k = 2 := by omega
    rcases hs with hk | hk
    · subst k
      apply witnessCompactExceptionalLog_higherDirectImage_of_charts h₀ h₁ hA hdet D hD 4 0 h₄'
      intro T Y hT g hg a ρ H
      exact (newtonExceptionalFour_flatCohomology_zero H).1
    · subst k
      apply witnessCompactExceptionalLog_higherDirectImage_of_charts h₀ h₁ hA hdet D hD 4 1 h₄'
      intro T Y hT g hg a ρ H
      exact (newtonExceptionalFour_flatCohomology_zero H).2
  · apply witnessCompactExceptionalLog_higherDirectImage_of_charts h₀ h₁ hA hdet D hD 5 0 h₅'
    intro T Y hT g hg a ρ H
    exact newtonExceptionalTop_flatCohomology_one_zero H

#print axioms witnessFinitePoint_mem_compRange
#print axioms witnessCompactExceptionalLog_higherDirectImage_of_charts
#print axioms witnessCompactExceptionalLog_lowDirectImages

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
