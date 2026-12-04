import MumfordUpstream.GaussianEquivariantTraceGraph
import MumfordUpstream.GaussianCompactOddQuotientTrace
import MumfordUpstream.GaussianCompactWordEquivariance
import MumfordUpstream.GaussianCompactWordSign
import MumfordUpstream.GaussianMarkedRationalWordMap
import MumfordUpstream.GaussianMarkedCupSpan
import MumfordUpstream.Mumford1969ProjectedCurveSupport

/-! The compact odd trace detects every marked word without a
polarization restriction on the selected curve comparison. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Module
open OAI.AlgebraicGeometry.ComplexMultiplication OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingDecomposition.CM
open Mumford.AbelianProducts Mumford.Betti Mumford.Cubic Mumford.QuaternionHodgeStructure
open Mumford.Coniveau (geometricConiveau)
open Mumford.Mumford1969LeraySupportAssembly
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianAuxiliaryCurves
open MumfordUpstream.GaussianWeierstrassPointQuotient MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

/-- Orthogonal Künneth decomposition in middle degree for the product
of five smooth projective curves, with the degree-one summand singled out. -/
def OrthogonalDegreeOneCurveProjection : Prop :=
  ∀ (C : Fin 5 → Variety) (hC : ∀ i, (C i).complexDimension = 1),
    ∃ P : Module.End ℚ ((productOfCurves C).rationalCohomology 5),
      P.comp P = P ∧
      P.range = Submodule.span ℚ (Set.range (fiveFactorCup C (curveFactorProjection C))) ∧
      ∀ a b, pairing (productOfCurves C) 5 5 (by rw [productOfCurves_complexDimension C hC]) (P a) b =
        pairing (productOfCurves C) 5 5 (by rw [productOfCurves_complexDimension C hC]) a (P b)

private abbrev P := gaussianCompactBettiProduct
private abbrev V (p : IncidenceIndex → ℂ) (hp : Function.Injective p) := compactPeriodVariety .gaussian p hp
private abbrev C (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  auxiliaryCurveFactors (V p hp) gaussianEllipticFactor

theorem exists_gaussianDegreeOneCurveProjection (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (kunneth : OrthogonalDegreeOneCurveProjection) :
    ∃ proj : Module.End ℚ ((P p hp).rationalCohomology 5),
      proj.comp proj = proj ∧
      proj.range = Submodule.span ℚ (Set.range
        (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))) ∧
      ∀ a b, pairing (P p hp) 5 5 (by rw [gaussianCompactBettiProduct_dimension]) (proj a) b =
        pairing (P p hp) 5 5 (by rw [gaussianCompactBettiProduct_dimension]) a (proj b) := by
  have hC : ∀ i, (C p hp i).complexDimension = 1 := by
    intro i
    fin_cases i
    · exact compactPeriod_complexDimension .gaussian p hp
    · exact compactPeriod_complexDimension .gaussian p hp
    · exact compactPeriod_complexDimension .gaussian p hp
    · exact compactAuxiliary_complexDimension .E₀
    · exact compactAuxiliary_complexDimension .E_g
  obtain ⟨proj,hProj,hRange,hAdj⟩ := kunneth (C p hp) hC
  exact ⟨proj,hProj,hRange.trans (gaussianCompactCupSpan_eq_curveCupSpan p hp).symm,hAdj⟩

private abbrev K := PrimitiveDeckField .gaussian
private abbrev ζ := positivePrimitiveDeckRoot .gaussian
private abbrev hζ := (positivePrimitiveDeckRoot_isPrimitive .gaussian).pow_eq_one

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

private abbrev σ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev ε := Mumford.QuadraticCompanion.chosenType (primitiveDeckField_finrank .gaussian) σ
private abbrev H (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

private abbrev projectedTrace {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (f : B →ₗ[ℚ] A) (S : Submodule ℚ B) (p : Module.End ℚ A) :
    S →ₗ[ℚ] A := p.comp (f.comp S.subtype)

private abbrev projectedTraceComplexRange {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (f : B →ₗ[ℚ] A) (S : Submodule ℚ B) (p : Module.End ℚ A) :=
  (projectedTrace f S p |>.baseChange ℂ).range

private abbrev WordsInProjectedTrace {I A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (f : B →ₗ[ℚ] A) (S : Submodule ℚ B) (p : Module.End ℚ A)
    (word : I → ℂ ⊗[ℚ] A) : Prop :=
  (∀ i, p.baseChange ℂ (word i) = word i) ∧ ∀ i, word i ∈ projectedTraceComplexRange f S p

private theorem wordsInProjectedTrace_of_range {I A B V : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup V] [Module ℚ V] (f : B →ₗ[ℚ] A)
    (S : Submodule ℚ B) (p : Module.End ℚ A) (T : V →ₗ[ℚ] A) (word : I → ℂ ⊗[ℚ] A)
    (hComp : p.comp T = T) (hRange : T.range ≤ (projectedTrace f S p).range)
    (hWord : ∀ i, word i ∈ (T.baseChange ℂ).range) : WordsInProjectedTrace f S p word := by
  refine ⟨?_,fun i => baseChange_range_mono _ _ hRange (hWord i)⟩
  intro i
  obtain ⟨a,ha⟩ := hWord i
  rw [← ha,← LinearMap.comp_apply,← LinearMap.baseChange_comp,hComp]

private theorem wordsInProjectedTrace_of_projected_range {I A B V : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup V] [Module ℚ V] (f : B →ₗ[ℚ] A)
    (S : Submodule ℚ B) (p : Module.End ℚ A) (T : V →ₗ[ℚ] A) (word : I → ℂ ⊗[ℚ] A)
    (hProj : p.comp p = p) (hRange : T.range ≤ p.range)
    (hLift : ∀ x, p (T x) ∈ (projectedTrace f S p).range)
    (hWord : ∀ i, word i ∈ (T.baseChange ℂ).range) : WordsInProjectedTrace f S p word := by
  have hFix (x : V) : p (T x) = T x := by
    obtain ⟨y,hy⟩ := hRange (LinearMap.mem_range_self T x)
    calc
      p (T x) = (p.comp p) y := (congrArg p hy).symm
      _ = p y := DFunLike.congr_fun hProj y
      _ = T x := hy
  apply wordsInProjectedTrace_of_range f S p T word (LinearMap.ext hFix) _ hWord
  rintro _ ⟨x,rfl⟩
  exact hFix x ▸ hLift x

private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) f 5

private abbrev openPull (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  pull (schemeComplexPointsFunctor.map (gaussianCompactBettiOpen p hp))

private def RotationFixedOnOpen (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (x : (P p hp).rationalCohomology 5) : Prop :=
  ∀ γ : OrderedRotations, pull (TopCat.ofHom (gaussianRotation p γ)) (openPull p hp x) = openPull p hp x

private def OddOnOpen (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (x : (P p hp).rationalCohomology 5) : Prop :=
  pull (gaussianOrderedSign p) (openPull p hp x) = -openPull p hp x

private abbrev CupSpan (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  Submodule.span ℚ (Set.range (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp)))

private theorem compactGraphProjectedLift (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (Y : GaussianQuotientFamily p) (G : GaussianEquivariantTraceGraph p hp Y)
    (proj : Module.End ℚ ((P p hp).rationalCohomology 5))
    (hAdj : ∀ a b, pairing (P p hp) 5 5 G.productDimension (proj a) b =
      pairing (P p hp) 5 5 G.productDimension a (proj b))
    (hImage : ∀ x, proj x ∈ CupSpan p hp)
    (x : (P p hp).rationalCohomology 5) (hFixed : RotationFixedOnOpen p hp x) (hOdd : OddOnOpen p hp x) :
    proj x ∈ (projectedTrace G.trace Y.odd proj).range := by
  letI : IsOpenImmersion G.openChart.left := G.chartOpen
  letI : IsOpenImmersion Y.openChart.left := Y.chartOpen
  obtain ⟨β,hβ,hT⟩ := gaussianProjectedTrace_has_compactOddQuotient_lift p hp (D := G.D) (W := Y.W)
    G.toProduct G.toQuotient G.openChart Y.openChart G.productPullback G.quotientPullback Y.sign Y.signSquare
    Y.chartSign G.quotientProper G.quotientGenericPoint G.quotientDegree G.graphDimension G.quotientDimension
    G.productDimension G.productPushPull proj proj hAdj hImage x hFixed hOdd
  have hβ' : β ∈ Y.odd := by
    change pullback Y.sign 5 β + β = 0
    rw [hβ,neg_add_cancel]
  exact ⟨⟨β,hβ'⟩,hT⟩

private theorem markedWords_openActions (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (m : MarkedPeriod E) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (B : CMKnownResults.CM.HodgeRealization (H m)) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (q : GaussianEllipticCompanionData σ R) (f : (V p hp).toOver ⟶ B.abelianVariety.toOver)
    (e : (E × E) ≃ₗ[K] (compactPeriodRationalPrimitiveProjector .gaussian p hp ζ hζ).range) (k : ℚ)
    (hPull : ∀ u, pullback f 1 (B.comparison u) = k • (e u).val)
    {S : Type} [AddCommGroup S] [Module ℚ S]
    (T : S →ₗ[ℚ] (P p hp).rationalCohomology 5)
    (hSpan : (T.baseChange ℂ).range = Submodule.span ℂ (Set.range
      (pulledProjectedWord m B R (C p hp) (auxiliaryCurveMaps m B R (V p hp) gaussianEllipticFactor f q.map) τ)))
    (x : S) : RotationFixedOnOpen p hp (T x) ∧ OddOnOpen p hp (T x) := by
  let d := gaussianEllipticMatchingActions q.ordinary q.ordinary_over q.quartic q.quartic_over
  refine ⟨?_,gaussianCompactWordRange_odd_on_open p hp m B R τ f q T hSpan x⟩
  intro γ
  have hFixed := gaussianCompactWordAction_fixed_on_range p hp m B R τ f e k hPull q.map d
    q.rotation_pullback T hSpan γ x
  have hOnChart := gaussianCompactWordAction_compatible p hp q.ordinary q.ordinary_over q.ordinary_chart
    q.quartic q.quartic_over q.quartic_generic γ
  exact compactGaussianWord_fixed_on_open p hp d γ (T x) hFixed hOnChart

theorem gaussianMarkedWords_have_compactOddTrace
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (Y : GaussianQuotientFamily p)
    (G : GaussianEquivariantTraceGraph p hp Y)
    (m : MarkedPeriod E) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (B : CMKnownResults.CM.HodgeRealization (H m)) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (q : GaussianEllipticCompanionData σ R) (f : (V p hp).toOver ⟶ B.abelianVariety.toOver)
    (e : (E × E) ≃ₗ[K] (compactPeriodRationalPrimitiveProjector .gaussian p hp ζ hζ).range) (k : ℚ)
    (hPull : ∀ u, pullback f 1 (B.comparison u) = k • (e u).val)
    (proj : Module.End ℚ ((P p hp).rationalCohomology 5))
    (hProj : proj.comp proj = proj)
    (hRange : proj.range = Submodule.span ℚ (Set.range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))))
    (hAdj : ∀ a b, pairing (P p hp) 5 5 G.productDimension (proj a) b =
      pairing (P p hp) 5 5 G.productDimension a (proj b)) :
    let g := auxiliaryCurveMaps m B R (V p hp) gaussianEllipticFactor f q.map
    let word : Bool × Mumford.QuaternionTriple.Word → ℂ ⊗[ℚ] ((P p hp).rationalCohomology 5) :=
      pulledProjectedWord m B R (C p hp) g τ
    WordsInProjectedTrace G.trace Y.odd proj word := by
  intro g word
  obtain ⟨D,T₀,hSpan₀⟩ := exists_gaussianMarkedRationalWordMap p hp m hE B R τ f q
  let M := nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D
  let T : M →ₗ[ℚ] (P p hp).rationalCohomology 5 := T₀
  have hSpan : (T.baseChange ℂ).range = Submodule.span ℂ (Set.range word) := hSpan₀
  have hCup := gaussianMarkedWordRange_le_cupSpan p hp m B R g τ T hSpan
  have hImage (x : (P p hp).rationalCohomology 5) : proj x ∈ Submodule.span ℚ (Set.range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))) := by
    rw [← hRange]
    exact LinearMap.mem_range_self proj x
  have hLift (x : M) : proj (T x) ∈ (projectedTrace G.trace Y.odd proj).range := by
    have hAct := markedWords_openActions p hp m τ B R q f e k hPull T hSpan x
    exact compactGraphProjectedLift p hp Y G proj hAdj hImage (T x) hAct.1 hAct.2
  have hWords (i : Bool × Mumford.QuaternionTriple.Word) : word i ∈ (T.baseChange ℂ).range := by
    rw [hSpan]
    exact Submodule.subset_span (Set.mem_range_self i)
  exact wordsInProjectedTrace_of_projected_range G.trace Y.odd proj T word hProj (hRange.symm ▸ hCup) hLift hWords

#print axioms exists_gaussianDegreeOneCurveProjection
#print axioms gaussianMarkedWords_have_compactOddTrace

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
