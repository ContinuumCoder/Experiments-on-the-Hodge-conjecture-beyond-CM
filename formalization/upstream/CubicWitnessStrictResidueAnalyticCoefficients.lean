import MumfordUpstream.CubicWitnessStrictRegularRealizationTerms
import MumfordUpstream.AdditiveHolomorphicCochainPullback
import MumfordUpstream.CubicWitnessStrictRegularLogComplement
import MumfordUpstream.AlgebraicTruncationOpenAnalyticTerms
import MumfordUpstream.CartierLogAnalyticOpenCoefficient
import MumfordUpstream.CartierRegularNumeratorComparison
import MumfordUpstream.RetainedProjectionReadout

/-! Reading the two strict-divisor residue coefficients in the
original regular divisor gives the actual ordinary logarithmic restriction. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicFormsModel CubicAmbientTopology CubicAmbientSeparation CubicProjectiveTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AlgebraicExteriorModuleSheaf MumfordUpstream.TwoTermResidueSequence
open MumfordUpstream.AlgebraicTruncationAnalyticClass MumfordUpstream.AlgebraicTruncationDerivedOpen
open MumfordUpstream.ComplexSheafPushforwardComparison MumfordUpstream.DerivedRestrictionAdjunction
open MumfordUpstream.TopologicalCochainPushforward MumfordUpstream.LastTermHypercohomologyPushforward
open MumfordUpstream.NativeHolomorphicSheafPullback MumfordUpstream.AdditiveHolomorphicBettiReadout
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Ab := AddCommGrpCat.{0}
private abbrev X : Over complexBase := Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)
private abbrev Y := witnessOriginalRegularOver
private abbrev U := TopCat.of (schemeComplexPoints Y)
private abbrev T := TopCat.of (X h₀ h₁ hA hdet D hD).left
private abbrev j := witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD
private abbrev f := (j h₀ h₁ hA hdet D hD).left.base
private abbrev a := Analytification.Base.analytificationMap Y
private abbrev P {X Y : TopCat.{0}} (p : X ⟶ Y) := TopCat.Sheaf.pushforward Ab p
private abbrev F := SheafOfModules.toSheaf (X h₀ h₁ hA hdet D hD).left.ringCatSheaf
private abbrev R := TopCat.Sheaf.pullback Ab (f h₀ h₁ hA hdet D hD)
private abbrev I := witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD
private abbrev hI := witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD
private abbrev hs := witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev Xproj := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD (hs h₀ h₁ hA hdet D hD hForm)
private abbrev hB := witnessStrictExceptionalLogBasis h₀ h₁ hA hdet D hD hForm
private abbrev D₀ := witnessStrictResidueDifferential h₀ h₁ hA hdet D hD hForm
private abbrev p := witnessStrictLogFirstTwo h₀ h₁ hA hdet D hD hForm
private abbrev m := witnessStrictOrdinaryToLogPlus h₀ h₁ hA hdet D hD hForm
private abbrev τ := witnessStrictResidueToRegularHolomorphic h₀ h₁ hA hdet D hD hForm
private abbrev n (q : ℕ) := additiveHolomorphicDegreeRead (M := (U : Type))
  (E := RegularSmoothness.NativeModel Y) q
private abbrev ψ (q : ℕ) := (P (a ≫ f h₀ h₁ hA hdet D hD)).map (n q).hom
private abbrev logRead (q : ℕ) (hq : 3 ≤ q) := witnessStrictLogRetainedRead h₀ h₁ hA hdet D hD hForm q hq

local instance strictRealizationRegularMetric : MetrizableSpace (schemeComplexPoints Y) := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace
variable [IsIntegral (X h₀ h₁ hA hdet D hD).left]
  [MetrizableSpace (schemeComplexPoints (X h₀ h₁ hA hdet D hD))]
  [Smooth (X h₀ h₁ hA hdet D hD).hom]
local instance strictRealizationOpenImmersion : IsOpenImmersion (j h₀ h₁ hA hdet D hD).left :=
  witnessOriginalRegularInStrict_isOpenImmersion h₀ h₁ hA hdet D hD
local instance strictRealizationPullbackAdditive : (R h₀ h₁ hA hdet D hD).Additive := by
  let h := preservesBinaryBiproducts_of_preservesBinaryCoproducts (R h₀ h₁ hA hdet D hD)
  exact (R h₀ h₁ hA hdet D hD).additive_of_preservesBinaryBiproducts
local instance strictRealizationPushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive :=
  ⟨by intros; rfl⟩

abbrev witnessStrictRegularLogAnalyticCoefficient (q : ℕ) :=
  cartierLogAnalyticOpenCoefficient (j h₀ h₁ hA hdet D hD) (I h₀ h₁ hA hdet D hD).subschemeι
    (hI h₀ h₁ hA hdet D hD) (witnessStrictBoundary_disjoint_originalRegular h₀ h₁ hA hdet D hD) q

private abbrev u :=
  underlyingCochainToPushforward (f h₀ h₁ hA hdet D hD)
    (algebraicTruncationOpenDirectMap (j h₀ h₁ hA hdet D hD) 3)
private abbrev v := underlyingCochainToPushforward a (algebraicTruncationHolomorphicDirectMap Y 3)
private abbrev l := witnessStrictLogToRegularTruncation h₀ h₁ hA hdet D hD hForm
private abbrev φ := additiveCochainPushforwardComp a (f h₀ h₁ hA hdet D hD) (u h₀ h₁ hA hdet D hD) v

theorem witnessStrictOrdinaryHolomorphic_precomp :
    m h₀ h₁ hA hdet D hD hForm ≫
      (p h₀ h₁ hA hdet D hD hForm ≫ τ h₀ h₁ hA hdet D hD hForm) =
    φ h₀ h₁ hA hdet D hD := by
  let m₀ := m h₀ h₁ hA hdet D hD hForm
  let l₀ := l h₀ h₁ hA hdet D hD hForm
  let f₀ := f h₀ h₁ hA hdet D hD
  let uh := witnessStrictLogToRegularTruncation_comp h₀ h₁ hA hdet D hD hForm
  let p₀ := p h₀ h₁ hA hdet D hD hForm
  let τ₀ := τ h₀ h₁ hA hdet D hD hForm
  let g := (P f₀).mapCochainComplexPlus.map v ≫
    (Mumford.DeligneIntersectionComplex.mapCochainComplexPlusCompNatIso (P a) (P f₀)
      (additivePushforwardComposition a f₀)).hom.app _
  have hh : p₀ ≫ τ₀ = l₀ ≫ g :=
    witnessStrictResidueToRegularHolomorphic_comp h₀ h₁ hA hdet D hD hForm
  exact (congrArg (m₀ ≫ ·) hh).trans
    ((Category.assoc m₀ l₀ g).symm.trans (congrArg (· ≫ g) uh))

private theorem precompDegreeRead {C : Type*} [Category C] [Abelian C]
    {I J K L : CochainComplex.Plus C} (m : I ⟶ J) (p : J ⟶ K) (t : K ⟶ L) (a : I ⟶ L)
    (h : m ≫ (p ≫ t) = a) (k : ℤ) {T : C} (r : L.obj.X k ⟶ T) :
    m.hom.f k ≫ p.hom.f k ≫ t.hom.f k ≫ r = a.hom.f k ≫ r := by
  have hp := congrArg (fun x => x.hom.f k) h
  change m.hom.f k ≫ (p.hom.f k ≫ t.hom.f k) = a.hom.f k at hp
  exact (show m.hom.f k ≫ p.hom.f k ≫ t.hom.f k ≫ r =
    (m.hom.f k ≫ (p.hom.f k ≫ t.hom.f k)) ≫ r by simp only [Category.assoc]).trans
      (congrArg (· ≫ r) hp)

private theorem ordinaryResidueCoeff (q : ℕ) (hq : 3 ≤ q) :
    (m h₀ h₁ hA hdet D hD hForm).hom.f (q : ℤ) ≫
      (p h₀ h₁ hA hdet D hD hForm).hom.f (q : ℤ) ≫
      (τ h₀ h₁ hA hdet D hD hForm).hom.f (q : ℤ) ≫ ψ h₀ h₁ hA hdet D hD q =
    (m h₀ h₁ hA hdet D hD hForm).hom.f (q : ℤ) ≫
      (logRead h₀ h₁ hA hdet D hD hForm q hq).hom ≫
      witnessStrictRegularLogAnalyticCoefficient h₀ h₁ hA hdet D hD q := by
  let j₀ := j h₀ h₁ hA hdet D hD
  let c := witnessStrictRegularLogAnalyticCoefficient h₀ h₁ hA hdet D hD q
  have hC := precompDegreeRead _ _ _ _
    (witnessStrictOrdinaryHolomorphic_precomp h₀ h₁ hA hdet D hD hForm) (q : ℤ)
    (ψ h₀ h₁ hA hdet D hD q)
  have hV := algebraicOrdinaryOpenAnalyticDegree j₀ 3 q hq
  have hR := witnessStrictOrdinaryToLog_retained_read h₀ h₁ hA hdet D hD hForm q hq
  have hB' := cartierRegularNumeratorInclusion_eq_intrinsic (Z := X h₀ h₁ hA hdet D hD)
    (I := I h₀ h₁ hA hdet D hD) (hI h₀ h₁ hA hdet D hD) (hB h₀ h₁ hA hdet D hD hForm) q
  have hc := cartierLogAnalyticOpenCoefficient_comp_regular j₀ (I h₀ h₁ hA hdet D hD).subschemeι
    (hI h₀ h₁ hA hdet D hD) (witnessStrictBoundary_disjoint_originalRegular h₀ h₁ hA hdet D hD) q
  have hEnd : (F h₀ h₁ hA hdet D hD).map (cartierRegularNumeratorInclusion (Z := X h₀ h₁ hA hdet D hD)
    (I := I h₀ h₁ hA hdet D hD) (hI h₀ h₁ hA hdet D hD) (hB h₀ h₁ hA hdet D hD hForm) q) ≫ c =
      ordinaryAnalyticDirectCoefficient j₀ q :=
    (congrArg (fun v => (F h₀ h₁ hA hdet D hD).map v ≫ c) hB').trans hc
  exact (hC.trans hV).trans ((Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ c) hR).trans (by simp only [Category.assoc,hEnd] <;> rfl)).symm

private abbrev M (q : ℕ) := (F h₀ h₁ hA hdet D hD).obj
  (cartierLogModule (X h₀ h₁ hA hdet D hD) (I h₀ h₁ hA hdet D hD).subschemeι q
    (hI h₀ h₁ hA hdet D hD))
private abbrev K := Mumford.TwoTermHypercohomology.twoTerm (D₀ h₀ h₁ hA hdet D hD hForm) 4

private theorem strictLogProjectionRead (q : ℕ) (hq : 3 ≤ q)
    (hq' : (q : ℤ) = 3 ∨ (q : ℤ) = 4)
    (e : (K h₀ h₁ hA hdet D hD hForm).obj.X (q : ℤ) ≅ M h₀ h₁ hA hdet D hD q)
    (he : (p h₀ h₁ hA hdet D hD hForm).hom.f (q : ℤ) ≫ e.hom =
      (logRead h₀ h₁ hA hdet D hD hForm q hq).hom) :
    e.inv ≫ (τ h₀ h₁ hA hdet D hD hForm).hom.f (q : ℤ) ≫ ψ h₀ h₁ hA hdet D hD q =
      witnessStrictRegularLogAnalyticCoefficient h₀ h₁ hA hdet D hD q := by
  let f₀ := f h₀ h₁ hA hdet D hD
  let j₀ := TopCat.Sheaf.pullbackPushforwardAdjunction Ab f₀
  let m₀ := m h₀ h₁ hA hdet D hD hForm
  let p₀ := p h₀ h₁ hA hdet D hD hForm
  letI : IsIso ((R h₀ h₁ hA hdet D hD).mapCochainComplexPlus.map m₀) :=
    witnessStrictOrdinaryToLog_originalRegular_isIso h₀ h₁ hA hdet D hD hForm
  letI : IsIso ((R h₀ h₁ hA hdet D hD).map (m₀.hom.f (q : ℤ))) :=
    pullbackCochainComponent_isIso (R h₀ h₁ hA hdet D hD) m₀ (q : ℤ)
  letI : IsIso (p₀.hom.f (q : ℤ)) :=
    witnessStrictLogFirstTwo_f_isIso h₀ h₁ hA hdet D hD hForm (q : ℤ) hq'
  let χ := additivePushforwardComposition a f₀
  have h := ordinaryResidueCoeff h₀ h₁ hA hdet D hD hForm q hq
  exact retainedProjection_read j₀ χ (m₀.hom.f (q : ℤ)) (p₀.hom.f (q : ℤ)) e
    ((τ h₀ h₁ hA hdet D hD hForm).hom.f (q : ℤ)) (ψ h₀ h₁ hA hdet D hD q)
    (witnessStrictRegularLogAnalyticCoefficient h₀ h₁ hA hdet D hD q) (m₀.hom.f (q : ℤ))
    (logRead h₀ h₁ hA hdet D hD hForm q hq).hom he rfl h

set_option linter.defProp false in
def witnessStrictResidueRegularHolomorphic_three_read :=
  strictLogProjectionRead h₀ h₁ hA hdet D hD hForm 3 le_rfl (Or.inl rfl)
    (twoTermPreviousTermIso (D₀ h₀ h₁ hA hdet D hD hForm) 4)
    (witnessStrictLogFirstTwo_three h₀ h₁ hA hdet D hD hForm)

set_option linter.defProp false in
def witnessStrictResidueRegularHolomorphic_four_read :=
  strictLogProjectionRead h₀ h₁ hA hdet D hD hForm 4 (by decide) (Or.inr rfl)
    (twoTermLastTermIso (D₀ h₀ h₁ hA hdet D hD hForm) 4)
    (witnessStrictLogFirstTwo_four h₀ h₁ hA hdet D hD hForm)

#print axioms witnessStrictOrdinaryHolomorphic_precomp
#print axioms witnessStrictResidueRegularHolomorphic_three_read
#print axioms witnessStrictResidueRegularHolomorphic_four_read

#print axioms witnessStrictOrdinaryHolomorphic_precomp
#print axioms ordinaryResidueCoeff

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

