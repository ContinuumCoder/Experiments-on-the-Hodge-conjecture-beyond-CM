import MumfordUpstream.GaussianMarkedGraphSupport
import MumfordUpstream.GaussianParameterUnitBoundary
import MumfordUpstream.GaussianEquivariantTraceGraph
import MumfordUpstream.ProjectiveBoundaryLocalization

/-! The actual compact graph sends the marked quotient boundary to
the kernel of the ordered degree-one projection. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Cubic Mumford.Betti
open Mumford.Coniveau (supportedCohomology supportedCohomology_eq_ker supportedCohomology_mono
  pullback_mem_supportedCohomology pushforward_transports_supportedCohomology
  pushforward_mem_supportedCohomology geometricConiveau pushforward_preserves_geometricConiveau
  ProjectiveBoundaryLocalizationDegreeFive supportedCohomology_le_divisorGysin_of_cover)
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianWeierstrassProjective MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev U (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (OrderedAffineRing p)
private abbrev V (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (WeierstrassOpenRing p)

theorem pushforward_mem_projKer_of_gaussianGraphBoundary (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) {D : Variety}
    (b : D.toOver ⟶ (gaussianCompactBettiProduct p hp).toOver) (u : U p ⟶ D.toOver)
    [IsOpenImmersion u.left]
    (hB : IsPullback (𝟙 (U p).left) u.left (gaussianCompactBettiOpen p hp).left b.left)
    (hD : 5 + 5 = 2 * D.complexDimension)
    (hP : 5 + 5 = 2 * (gaussianCompactBettiProduct p hp).complexDimension)
    (proj adjoint : Module.End ℚ ((gaussianCompactBettiProduct p hp).rationalCohomology 5))
    (hAdj : ∀ a c, pairing _ 5 5 hP (proj a) c = pairing _ 5 5 hP a (adjoint c))
    (hIm : ∀ c, adjoint c ∈ Submodule.span ℚ (range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))))
    (x : D.rationalCohomology 5)
    (hx : x ∈ supportedCohomology D (range (schemeComplexPoints.map u))ᶜ 5) :
    proj (pushforward b 5 5 5 hD hP x) = 0 := by
  let j := gaussianCompactBettiOpen p hp
  let R : Set D.analyticSpace := (range (schemeComplexPoints.map u))ᶜ
  let Z : Set (gaussianCompactBettiProduct p hp).analyticSpace := (range (schemeComplexPoints.map j))ᶜ
  let : IsOpenImmersion j.left := by
    change IsOpenImmersion ((gaussianOrderedAffineChartOpen p hp).left ≫
      (gaussianCompactBettiProductIso p hp).inv.left)
    infer_instance
  have hR : IsClosed R :=
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion u).isOpen_range.isClosed_compl
  have hZ : IsClosed Z :=
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isOpen_range.isClosed_compl
  have hRZ : R = (pointsMap b) ⁻¹' Z := by
    change (range (schemeComplexPoints.map u))ᶜ = schemeComplexPoints.map b ⁻¹' (range (schemeComplexPoints.map j))ᶜ
    rw [complexPoint_range_eq_preimage_of_pullback (𝟙 _) u j b hB, preimage_compl]
  have hz := pushforward_transports_supportedCohomology b 5 hD hP hR hZ (fun _ h => hRZ.le h) hx
  have he : Zᶜ = range (schemeComplexPoints.map (gaussianCompactBettiOpen p hp)) := compl_compl _
  have hKer : supportedCohomology (gaussianCompactBettiProduct p hp) Z 5 =
      (subspaceCohomologyRestriction (ModuleCat.of ℚ ℚ)
        (TopCat.of (gaussianCompactBettiProduct p hp).analyticSpace)
        (range (schemeComplexPoints.map (gaussianCompactBettiOpen p hp))) 5).hom.ker := by
    rw [supportedCohomology_eq_ker]
    exact congrArg (fun z : Set (gaussianCompactBettiProduct p hp).analyticSpace =>
      (subspaceCohomologyRestriction (ModuleCat.of ℚ ℚ)
        (TopCat.of (gaussianCompactBettiProduct p hp).analyticSpace) z 5).hom.ker) he
  apply gaussianCompactProjected_eq_zero_of_openRestriction p hp hP proj adjoint hAdj hIm
  exact LinearMap.mem_ker.mp (hKer ▸ hz)

theorem pullback_mem_gaussianGraphBoundary_of_supported_quotientBoundary (p : IncidenceIndex → ℂ)
    {D W : Variety} (f : D.toOver ⟶ W.toOver) (u : U p ⟶ D.toOver) (v : V p ⟶ W.toOver)
    (hF : IsPullback (gaussianWeierstrassOpenMap p).left u.left v.left f.left)
    (β : W.rationalCohomology 5)
    (hβ : β ∈ supportedCohomology W (range (schemeComplexPoints.map v))ᶜ 5) :
    pullback f 5 β ∈ supportedCohomology D (range (schemeComplexPoints.map u))ᶜ 5 := by
  apply pullback_mem_supportedCohomology f _ 5 hβ
  change schemeComplexPoints.map f ⁻¹' (range (schemeComplexPoints.map v))ᶜ ⊆
    (range (schemeComplexPoints.map u))ᶜ
  rw [complexPoint_range_eq_preimage_of_pullback _ _ _ _ hF, preimage_compl]

theorem gaussianParameter_special_fibres_avoid_quotientOpen (p : IncidenceIndex → ℂ)
    {W : Variety} (π : W.toOver ⟶ gaussianWeierstrassProjective p) (v : V p ⟶ W.toOver)
    (h : v ≫ π = gaussianWeierstrassProjectiveOpen p) :
    {x : W.analyticSpace | (schemeComplexPoints.map (π ≫ gaussianWeierstrassProjectiveParameter p)) x =
        finiteParameterPoint 0 ∨
      (schemeComplexPoints.map (π ≫ gaussianWeierstrassProjectiveParameter p)) x = reciprocalParameterPoint 0} ⊆
      (range (schemeComplexPoints.map v))ᶜ := by
  intro x hx hxOpen
  obtain ⟨y,rfl⟩ := hxOpen
  have he : v ≫ π ≫ gaussianWeierstrassProjectiveParameter p = gaussianWeierstrassParameter p := by
    rw [← Category.assoc, h, gaussianWeierstrassProjectiveOpen_parameter]
  have hPoint :
      schemeComplexPoints.map (π ≫ gaussianWeierstrassProjectiveParameter p) (schemeComplexPoints.map v y) =
        schemeComplexPoints.map (gaussianWeierstrassParameter p) y := by
    rw [← schemeComplexPoints.map_comp,he]
  obtain ⟨χ,rfl⟩ := (affineSchemePointEquiv (WeierstrassOpenRing p)).surjective y
  have hValue := unitParameterMorphism_point (weierstrassParameterUnit p) χ
  rcases hx with hx | hx
  · exact hValue.2 (nativeFiniteParameterPoint_injective ((hPoint.trans hValue.1).symm.trans hx))
  · exact nativeFiniteParameterPoint_ne_infinity _ ((hPoint.trans hValue.1).symm.trans hx)

#print axioms pushforward_mem_projKer_of_gaussianGraphBoundary
#print axioms pullback_mem_gaussianGraphBoundary_of_supported_quotientBoundary
#print axioms gaussianParameter_special_fibres_avoid_quotientOpen

/-- Pullback preserves the second coniveau of degree-five cohomology
between smooth projective fivefolds. -/
def GeometricConiveauPullbackInDegreeFive : Prop :=
  ∀ {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (_ : X.complexDimension = 5)
    (_ : Y.complexDimension = 5) {a : Y.rationalCohomology 5},
    a ∈ geometricConiveau Y 2 5 → pullback f 5 a ∈ geometricConiveau X 2 5

theorem gaussianTrace_preserves_geometricConiveau (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) {Y : GaussianQuotientFamily p} (G : GaussianEquivariantTraceGraph p hp Y)
    (moving : GeometricConiveauPullbackInDegreeFive) :
    geometricConiveau Y.W 2 5 ≤ (geometricConiveau (gaussianCompactBettiProduct p hp) 2 5).comap G.trace := by
  intro a ha
  have hD := G.graphDimension
  have hP := G.productDimension
  have hY := G.quotientDimension
  exact pushforward_preserves_geometricConiveau G.toProduct G.productProper 5 hD hP
    (by omega) (moving G.toQuotient (by omega) (by omega) ha)

theorem gaussianTrace_projected_kills_horizontalBoundary (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) {Y : GaussianQuotientFamily p} (G : GaussianEquivariantTraceGraph p hp Y)
    (proj adjoint : Module.End ℚ ((gaussianCompactBettiProduct p hp).rationalCohomology 5))
    (hAdj : ∀ a c, pairing _ 5 5 G.productDimension (proj a) c =
      pairing _ 5 5 G.productDimension a (adjoint c))
    (hIm : ∀ c, adjoint c ∈ Submodule.span ℚ (range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))))
    {E : Variety} (j : E.toOver ⟶ Y.W.toOver) (hE : 3 + 5 = 2 * E.complexDimension)
    (hj : ∀ x, pointsMap j x ∉ range (schemeComplexPoints.map Y.openChart))
    (a : E.rationalCohomology 3) :
    proj (G.trace (pushforward j 3 5 5 hE G.quotientDimension a)) = 0 := by
  let : IsOpenImmersion Y.openChart.left := Y.chartOpen
  let : IsOpenImmersion G.openChart.left := G.chartOpen
  have hClosed : IsClosed (range (schemeComplexPoints.map Y.openChart))ᶜ :=
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion Y.openChart).isOpen_range.isClosed_compl
  have hβ := pushforward_mem_supportedCohomology j 3 hE G.quotientDimension hClosed hj a
  have hβD := pullback_mem_gaussianGraphBoundary_of_supported_quotientBoundary p G.toQuotient G.openChart
    Y.openChart G.quotientPullback _ hβ
  exact pushforward_mem_projKer_of_gaussianGraphBoundary p hp G.toProduct G.openChart G.productPullback
    G.graphDimension G.productDimension proj adjoint hAdj hIm _ hβD

theorem gaussianTrace_boundaryGysin_mem_coniveau_sup_projKer (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) {Y : GaussianQuotientFamily p} (G : GaussianEquivariantTraceGraph p hp Y)
    (moving : GeometricConiveauPullbackInDegreeFive)
    (proj adjoint : Module.End ℚ ((gaussianCompactBettiProduct p hp).rationalCohomology 5))
    (hAdj : ∀ a c, pairing _ 5 5 G.productDimension (proj a) c =
      pairing _ 5 5 G.productDimension a (adjoint c))
    (hIm : ∀ c, adjoint c ∈ Submodule.span ℚ (range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))))
    {E : Variety} (j : E.toOver ⟶ Y.W.toOver) (hProper : IsProper j.left)
    (hE : 3 + 5 = 2 * E.complexDimension)
    (h : (∀ x, pointsMap j x ∉ range (schemeComplexPoints.map Y.openChart)) ∨
      geometricConiveau E 1 3 = ⊤)
    (a : E.rationalCohomology 3) :
    G.trace (pushforward j 3 5 5 hE G.quotientDimension a) ∈
      geometricConiveau (gaussianCompactBettiProduct p hp) 2 5 ⊔ proj.ker := by
  rcases h with hj | hBlochSrinivas
  · have hz : G.trace (pushforward j 3 5 5 hE G.quotientDimension a) ∈ proj.ker :=
      LinearMap.mem_ker.mpr
        (gaussianTrace_projected_kills_horizontalBoundary p hp G proj adjoint hAdj hIm j hE hj a)
    exact (show proj.ker ≤ geometricConiveau (gaussianCompactBettiProduct p hp) 2 5 ⊔ proj.ker
      from le_sup_right) hz
  · have hW := G.quotientDimension
    have ha : a ∈ geometricConiveau E 1 3 := by rw [hBlochSrinivas]; trivial
    have hb := pushforward_preserves_geometricConiveau j hProper 3 hE hW
      (r := 1) (s := 2) (by omega) ha
    exact (show geometricConiveau (gaussianCompactBettiProduct p hp) 2 5 ≤ _ from le_sup_left)
      (gaussianTrace_preserves_geometricConiveau p hp G moving hb)

/-- The image of the Gysin map for any smooth model of a component
above either missing section is killed by the projected trace. -/
theorem gaussianTrace_specialFibreGysin_mem_projKer (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) {Y : GaussianQuotientFamily p} (G : GaussianEquivariantTraceGraph p hp Y)
    (proj adjoint : Module.End ℚ ((gaussianCompactBettiProduct p hp).rationalCohomology 5))
    (hAdj : ∀ a c, pairing _ 5 5 G.productDimension (proj a) c =
      pairing _ 5 5 G.productDimension a (adjoint c))
    (hIm : ∀ c, adjoint c ∈ Submodule.span ℚ (range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))))
    {E : Variety} (j : E.toOver ⟶ Y.W.toOver) (hE : 3 + 5 = 2 * E.complexDimension)
    (h : ∀ x, schemeComplexPoints.map Y.parameter (pointsMap j x) = finiteParameterPoint 0 ∨
      schemeComplexPoints.map Y.parameter (pointsMap j x) = reciprocalParameterPoint 0) :
    (pushforward j 3 5 5 hE G.quotientDimension).range ≤ proj.ker.comap G.trace := by
  rintro _ ⟨a,rfl⟩
  exact LinearMap.mem_ker.mpr
    (gaussianTrace_projected_kills_horizontalBoundary p hp G proj adjoint hAdj hIm j hE
      (fun x => gaussianParameter_special_fibres_avoid_quotientOpen
        p Y.model Y.openChart Y.chartModel (h x)) a)

/-- The Gysin sum supplied by projective localization is sent to
coniveau two modulo the kernel of the projection. -/
theorem gaussianTrace_supported_le_coniveau_sup_projKer_of_gysin (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) {Y : GaussianQuotientFamily p} (G : GaussianEquivariantTraceGraph p hp Y)
    (moving : GeometricConiveauPullbackInDegreeFive)
    (proj adjoint : Module.End ℚ ((gaussianCompactBettiProduct p hp).rationalCohomology 5))
    (hAdj : ∀ a c, pairing _ 5 5 G.productDimension (proj a) c =
      pairing _ 5 5 G.productDimension a (adjoint c))
    (hIm : ∀ c, adjoint c ∈ Submodule.span ℚ (range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))))
    (Z : Set Y.W.analyticSpace) {I : Type*}
    (E : I → Variety) (j : ∀ i, (E i).toOver ⟶ Y.W.toOver)
    (hProper : ∀ i, IsProper (j i).left) (hE : ∀ i, 3 + 5 = 2 * (E i).complexDimension)
    (hGysin : supportedCohomology Y.W Z 5 ≤
      ⨆ i, (pushforward (j i) 3 5 5 (hE i) G.quotientDimension).range)
    (hComponent : ∀ i, (∀ x, pointsMap (j i) x ∉ range (schemeComplexPoints.map Y.openChart)) ∨
      geometricConiveau (E i) 1 3 = ⊤) :
    supportedCohomology Y.W Z 5 ≤
      (geometricConiveau (gaussianCompactBettiProduct p hp) 2 5 ⊔ proj.ker).comap G.trace := by
  apply hGysin.trans
  apply iSup_le
  intro i
  rintro _ ⟨a,rfl⟩
  exact gaussianTrace_boundaryGysin_mem_coniveau_sup_projKer p hp G moving proj adjoint hAdj hIm
    (j i) (hProper i) (hE i) (hComponent i) a

/-- The compact corrections leave only the kernel of restriction to the
remaining marked open. The Gysin calculation then applies to every odd class. -/
theorem gaussianTrace_odd_le_of_localizedCorrections (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) {Y : GaussianQuotientFamily p} (G : GaussianEquivariantTraceGraph p hp Y)
    (moving : GeometricConiveauPullbackInDegreeFive) (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (proj adjoint : Module.End ℚ ((gaussianCompactBettiProduct p hp).rationalCohomology 5))
    (hAdj : ∀ a c, pairing _ 5 5 G.productDimension (proj a) c =
      pairing _ 5 5 G.productDimension a (adjoint c))
    (hIm : ∀ c, adjoint c ∈ Submodule.span ℚ (range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))))
    (hCorrections : ∀ b : Y.odd, ∃ (a : Y.W.rationalCohomology 5)
      (Z : Set Y.W.analyticSpace) (k : ℕ) (E : Fin k → Variety) (j : ∀ i, (E i).toOver ⟶ Y.W.toOver),
      a ∈ geometricConiveau Y.W 2 5 ∧ (b.val-a) ∈ supportedCohomology Y.W Z 5 ∧
      Z ⊆ ⋃ i, range (pointsMap (j i)) ∧
      (∀ i, IsProper (j i).left) ∧ (∀ i, 3 + 5 = 2 * (E i).complexDimension) ∧
      (∀ i, (∀ x, pointsMap (j i) x ∉ range (schemeComplexPoints.map Y.openChart)) ∨
        geometricConiveau (E i) 1 3 = ⊤)) :
    Y.odd.map G.trace ≤ geometricConiveau (gaussianCompactBettiProduct p hp) 2 5 ⊔ proj.ker := by
  rintro _ ⟨b,hb,rfl⟩
  obtain ⟨a,Z,k,E,j,ha,hb',hZ,hProper,hE,hComp⟩ := hCorrections ⟨b,hb⟩
  have hG := supportedCohomology_le_divisorGysin_of_cover localization Y.W G.quotientDimension
    k E j hProper hE Z hZ
  have h₁ : G.trace a ∈ geometricConiveau (gaussianCompactBettiProduct p hp) 2 5 ⊔ proj.ker :=
    (show geometricConiveau (gaussianCompactBettiProduct p hp) 2 5 ≤ _ from le_sup_left)
      (gaussianTrace_preserves_geometricConiveau p hp G moving ha)
  have h₂ : G.trace (b-a) ∈ geometricConiveau (gaussianCompactBettiProduct p hp) 2 5 ⊔ proj.ker :=
    gaussianTrace_supported_le_coniveau_sup_projKer_of_gysin p hp G moving proj adjoint hAdj hIm Z
      E j hProper hE hG hComp hb'
  have ht := Submodule.add_mem _ h₁ h₂
  have hab : a + (b-a) = b := by abel
  rwa [← map_add, hab] at ht

#print axioms gaussianTrace_preserves_geometricConiveau
#print axioms gaussianTrace_projected_kills_horizontalBoundary
#print axioms gaussianTrace_boundaryGysin_mem_coniveau_sup_projKer
#print axioms gaussianTrace_specialFibreGysin_mem_projKer
#print axioms gaussianTrace_supported_le_coniveau_sup_projKer_of_gysin
#print axioms gaussianTrace_odd_le_of_localizedCorrections

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
