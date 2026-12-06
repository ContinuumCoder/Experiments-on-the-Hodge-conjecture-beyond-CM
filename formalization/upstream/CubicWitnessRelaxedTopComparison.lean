import MumfordUpstream.CubicNewtonRelaxedTopModule
import MumfordUpstream.CubicWitnessRelaxedComparison
import MumfordUpstream.CubicWitnessRelaxedFiveToOriginal

/-! The actual compact relaxed top coefficient and the Newton
coefficient have the same pullback along the pointed étale comparison. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory
open OAI.AlgebraicGeometry.Divisors.LineBundles OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance doublePoleComparisonMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private abbrev Cartier {X E : Scheme.{0}} (c : E ⟶ X) :=
  Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals c
private abbrev H {X : Scheme.{0}} (I : X.IdealSheafData) := Invertible.Scheme.Modules.IsInvertible
  (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)

theorem cartierRelaxedDoubleModules_sameEtaleDivisors
    {X Y Z : Over complexBase} (f : Z ⟶ X) (g : Z ⟶ Y)
    [Etale f.left] [Etale g.left] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
    (E G : X.left.IdealSheafData) (E' G' : Y.left.IdealSheafData)
    (hE : Cartier E.subschemeι) (hE' : Cartier E'.subschemeι)
    (hG : Cartier G.subschemeι) (hG' : Cartier G'.subschemeι)
    (h₀ : H E) (h₁ : H E') (hExceptional : E.comap f.left = E'.comap g.left)
    (hStrict : G.comap f.left = G'.comap g.left) (q : ℕ) :
    Nonempty ((Scheme.Modules.pullback f.left).obj (relaxedDoubleModule (G := G) h₀ q) ≅
      (Scheme.Modules.pullback g.left).obj (relaxedDoubleModule (G := G') h₁ q)) := by
  let F := Scheme.Modules.pullback f.left
  let F' := Scheme.Modules.pullback g.left
  let : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f.left
  let : F'.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal g.left
  obtain ⟨e⟩ := cartierLogModules_sameEtaleBoundary f g E E' hE hE' h₀ h₁ hExceptional q
  obtain ⟨p⟩ := cartierPoleModules_sameEtaleDivisor f g G G' hG hG' hStrict
  let p₂ := (Functor.Monoidal.μIso F (poleLine X G.subschemeι) (poleLine X G.subschemeι)).symm ≪≫
    (p ⊗ᵢ p) ≪≫ Functor.Monoidal.μIso F' (poleLine Y G'.subschemeι) (poleLine Y G'.subschemeι)
  exact ⟨(Functor.Monoidal.μIso F _ _).symm ≪≫ (e ⊗ᵢ p₂) ≪≫ Functor.Monoidal.μIso F' _ _⟩

#print axioms cartierRelaxedDoubleModules_sameEtaleDivisors

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open AlgebraicExteriorModuleSheaf CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open MumfordUpstream.AffineCoverDirectImageComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000

local instance compactRelaxedDoubleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev m := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev π := (m h₀ h₁ hA hdet D hD).toBase
private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev N : Over complexBase := Over.mk witnessNewtonToComplex
private abbrev Gₙ (j : Fin 2) := newtonStrictIdeal (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j)
private abbrev L := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD

def witnessOriginalCentrePoint (j : Fin 2) : Spec (.of ℂ) ⟶ cubicAmbientScheme :=
  Spec.map (CommRingCat.ofHom (eval (actualFramedCenter (witnessRows ℂ) 8 j))) ≫ witnessFiniteAffineEmbedding

def witnessNewtonOriginPoint : Spec (.of ℂ) ⟶ ambientNewtonSpace :=
  Spec.map (CommRingCat.ofHom (eval (0 : Fin 5 → ℂ)))

set_option maxHeartbeats 7800000 in
private theorem exists_pointedNewtonChart_with_point (j : Fin 2) :
    ∃ (c : PointedNewtonChart h₀ h₁ hA hdet D hD j) (p : Spec (.of ℂ) ⟶ c.T),
      p ≫ c.g = witnessOriginalCentrePoint j ∧ p ≫ c.f = witnessNewtonOriginPoint := by
  obtain ⟨d,a,b,ha,hb,hf,hg,hI,p,hp₀,hp₁⟩ :=
    witnessCompactModification_commonNewton_etale h₀ h₁ hA hdet D j hD
  let B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d
  let g : NewtonAmbientRing →+* B := witnessOriginalEtaleMap h₀ h₁ hA hdet D j d
  let f : NewtonAmbientRing →+* B := witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d
  let G : CommRingCat.of NewtonAmbientRing ⟶ CommRingCat.of B := CommRingCat.ofHom g
  let F : CommRingCat.of NewtonAmbientRing ⟶ CommRingCat.of B := CommRingCat.ofHom f
  let rho := ReesGrading.Construction.affineBlowupToSpec (ampleMonomialIdeal.map f)
  let g₀ := Spec.map G ≫ witnessFiniteAffineEmbedding
  let f₀ := Spec.map F
  let : Etale (Spec.map G) := hg
  have hg₀ : Etale g₀ := inferInstanceAs (Etale (Spec.map G ≫ witnessFiniteAffineEmbedding))
  let p₀ : CommRingCat.of B ⟶ CommRingCat.of ℂ := CommRingCat.ofHom p
  have hPoint₀ : F ≫ p₀ = CommRingCat.ofHom (eval (0 : Fin 5 → ℂ)) := by
    apply CommRingCat.hom_ext
    exact hp₀
  have hPoint₁ : G ≫ p₀ = CommRingCat.ofHom (eval (actualFramedCenter (witnessRows ℂ) 8 j)) := by
    apply CommRingCat.hom_ext
    exact hp₁
  have hx := witnessFinitePoint_mem_compRange G j p₀ hPoint₁
  have hBase : g₀ ≫ cubicAmbientToComplex =
      f₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)) :=
    (Category.assoc _ _ _).trans (witnessCommonBaseStructure_eq h₀ h₁ hA hdet D j d)
  have hE : (E h₀ h₁ hA hdet D hD).comap a = newtonExceptionalIdeal.comap b :=
    commonNewton_reducedBoundary_comap_eq h₀ h₁ hA hdet D hD (B := B) f g
      (by exact hI) rho a b (by exact hf) (by exact hg) (by exact ha) (by exact hb)
  let : Etale a := MorphismProperty.of_isPullback ha.flip hg₀
  let : Etale b := MorphismProperty.of_isPullback hb.flip hf
  refine ⟨⟨Spec (.of B),_,g₀,f₀,a,b,rho,inferInstance,hg₀,hf,ha,hb,hBase,hE,?_,hx⟩,Spec.map p₀,?_,?_⟩
  · rintro ⟨κ,δ,f',G',hκ,hFace,hG',hForm⟩
    exact witnessStrictNewton_comap_eq h₀ h₁ hA hdet D hD j d rho a b hI ha.w hb.w
      κ δ f' hκ hFace G' hG' hForm
  · change Spec.map p₀ ≫ (Spec.map G ≫ witnessFiniteAffineEmbedding) = witnessOriginalCentrePoint j
    rw [← Category.assoc, ← Spec.map_comp, hPoint₁, witnessOriginalCentrePoint]
  · change Spec.map p₀ ≫ Spec.map F = witnessNewtonOriginPoint
    rw [← Spec.map_comp, hPoint₀, witnessNewtonOriginPoint]

variable (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
  κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
  witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)

include hForm in
private theorem witnessTopStrictIdeal_cartier :
    Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (J h₀ h₁ hA hdet D hD).ker.subschemeι := by
  intro x
  obtain ⟨U,hU,g,hg,hJ⟩ := witnessStrictIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD hForm x
  refine ⟨U,hU,g,hg,?_⟩
  rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]
  exact hJ

include hForm in
theorem witnessRelaxedDoublePole_isQuasicoherent :
    (L h₀ h₁ hA hdet D hD).IsQuasicoherent := by
  let A := Y h₀ h₁ hA hdet D hD
  let I := (J h₀ h₁ hA hdet D hD).ker
  let E₀ := E h₀ h₁ hA hdet D hD
  let hE := witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD
  let : Smooth A.hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  let F := cartierLogModule A E₀.subschemeι 5 hE
  let P := poleLine A I.subschemeι
  have hP : Invertible.Scheme.Modules.IsInvertible P :=
    (cartierIdealModule_isInvertible I.subschemeι
      (witnessTopStrictIdeal_cartier h₀ h₁ hA hdet D hD hForm)).dual
  let : F.IsQuasicoherent := cartierLogModule_isQuasicoherent A E₀.subschemeι 5 hE
  let : (F ⊗ P).IsQuasicoherent := hP.tensorObj_isQuasicoherent
  let qc := Quasicoherent.Scheme.Modules.isQuasicoherent A.left
  exact qc.prop_of_iso (α_ F P P) hP.tensorObj_isQuasicoherent

include hForm in
theorem witnessRelaxedDoubleTop_comparisonCharts (j : Fin 2) :
    ∃ c : ComparisonChart (π := π h₀ h₁ hA hdet D hD) (π' := witnessNewtonToAmbient)
        (L h₀ h₁ hA hdet D hD) doublePoleCoefficient,
      Etale c.g' ∧ witnessFiniteAffineEmbedding (witnessFinitePoint j) ∈ c.imageOpen ∧
        ∃ p : Spec (.of ℂ) ⟶ c.T,
          p ≫ c.g = witnessOriginalCentrePoint j ∧ p ≫ c.g' = witnessNewtonOriginPoint := by
  obtain ⟨c,p,hp₀,hp₁⟩ := exists_pointedNewtonChart_with_point h₀ h₁ hA hdet D hD j
  let A := Y h₀ h₁ hA hdet D hD
  have hBase : c.a ≫ A.hom = c.b ≫ N.hom := by
    change c.a ≫ (π h₀ h₁ hA hdet D hD ≫ cubicAmbientToComplex) = _
    rw [← Category.assoc, c.left.w, Category.assoc, c.base_agrees,
      ← Category.assoc, ← c.right.w, Category.assoc]
    rfl
  let T : Over complexBase := Over.mk (c.a ≫ A.hom)
  let α : T ⟶ A := Over.homMk c.a rfl
  let β : T ⟶ N := Over.homMk c.b hBase.symm
  let : Etale c.g := c.g_etale
  let : Etale c.f := c.f_etale
  let : Etale c.a := MorphismProperty.of_isPullback c.left.flip c.g_etale
  let : Etale α.left := inferInstanceAs (Etale c.a)
  let : Etale β.left := MorphismProperty.of_isPullback c.right.flip c.f_etale
  let : Smooth A.hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  let : Smooth N.hom := witnessNewtonStructure_smooth
  let : Smooth T.hom := inferInstanceAs (Smooth (c.a ≫ A.hom))
  obtain ⟨κ,δ,F,G,hκ,ht,hG,hF⟩ := hForm j
  have hG' : Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (Gₙ h₀ h₁ hA hdet D j).subschemeι := by
    change Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals
      (newtonStrictIdeal (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j)).subschemeι
    rw [hF]
    exact newtonStrictIdeal_cartier κ δ F hκ ht G hG
  obtain ⟨e⟩ := cartierRelaxedDoubleModules_sameEtaleDivisors α β (E h₀ h₁ hA hdet D hD)
    (J h₀ h₁ hA hdet D hD).ker newtonExceptionalIdeal (Gₙ h₀ h₁ hA hdet D j)
    (witnessCompactExceptionalHasRegularPrincipalImageIdeals h₀ h₁ hA hdet D hD)
    newtonExceptionalHasRegularPrincipalImageIdeals
    (witnessTopStrictIdeal_cartier h₀ h₁ hA hdet D hD hForm) hG'
    (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD) newtonExceptionalIdeal_isInvertible
    c.boundary_agrees (c.strict_agrees (hForm j)) 5
  let e₀ : doublePoleCoefficient ≅ newtonRelaxedDoubleTop (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j) := by
    rw [hF]
    exact newtonRelaxedTopModuleIso κ δ F hκ ht G hG
  exact ⟨⟨c.T,c.Y,c.g,c.f,c.a,c.b,c.p,c.affine,inferInstance,inferInstance,c.g.isOpenMap,
    c.left,c.right,e ≪≫ ((Scheme.Modules.pullback c.b).mapIso e₀).symm⟩,c.f_etale,c.contains_center,p,hp₀,hp₁⟩

#print axioms witnessRelaxedDoubleTop_comparisonCharts
#print axioms witnessRelaxedDoublePole_isQuasicoherent

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
