import MumfordUpstream.CubicWitnessRegularLogCoefficients
import MumfordUpstream.CubicWitnessStrictRelaxedComplement
import MumfordUpstream.CartierLogAnalyticComplementComposition
import MumfordUpstream.CubicWitnessRegularAnalyticSquare

/-! The normalized logarithmic coefficients on the actual compact
modification restrict to the original regular complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000
set_option maxRecDepth 12500

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev t := witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD
private abbrev X := witnessRegularAmbientOver
private abbrev U := witnessOriginalComplementOver
private abbrev k := witnessRegularAmbientToModification h₀ h₁ hA hdet D hD
private abbrev j := witnessOriginalComplementInRegular
private abbrev p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
private abbrev g := witnessModificationComplementInclusion h₀ h₁ hA hdet D hD
private abbrev J := witnessRegularDivisorInclusion.left.ker

abbrev witnessRegularComplementIntoModification : U ⟶ Y h₀ h₁ hA hdet D hD :=
  j ≫ k h₀ h₁ hA hdet D hD

local instance regularComplementIntoModificationOpen :
    IsOpenImmersion (witnessRegularComplementIntoModification h₀ h₁ hA hdet D hD).left :=
  inferInstanceAs (IsOpenImmersion (j.left ≫ (k h₀ h₁ hA hdet D hD).left))

theorem witnessRegularComplementIntoModification_range :
    (witnessRegularComplementIntoModification h₀ h₁ hA hdet D hD).left.opensRange =
      (g h₀ h₁ hA hdet D hD).left.opensRange := by
  let p₀ := p h₀ h₁ hA hdet D hD
  let j₀ := (witnessRegularComplementIntoModification h₀ h₁ hA hdet D hD).left
  let j₁ := (g h₀ h₁ hA hdet D hD).left
  have hp : p₀.left ≫ j₀ = j₁ := by
    change p₀.left ≫ (j.left ≫ (k h₀ h₁ hA hdet D hD).left) = j₁
    rw [← Category.assoc]
    exact witnessCommonOpen_through_regularAmbient h₀ h₁ hA hdet D hD
  let : IsIso p₀.left := inferInstanceAs (IsIso ((Over.forget complexBase).map p₀))
  apply Opens.ext
  change Set.range j₀ = Set.range j₁
  rw [← hp]
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨u,hu⟩ := p₀.left.homeomorph.surjective v
    exact ⟨u,congrArg j₀ hu⟩
  · rintro ⟨u,rfl⟩
    exact ⟨p₀.left u,rfl⟩

theorem witnessCrossingIdeal_disjoint_regularComplement (x : (t h₀ h₁ hA hdet D hD).subscheme) :
    (t h₀ h₁ hA hdet D hD).subschemeι x ∉
      (witnessRegularComplementIntoModification h₀ h₁ hA hdet D hD).left.opensRange := by
  rw [witnessRegularComplementIntoModification_range]
  have hR : (g h₀ h₁ hA hdet D hD).left.opensRange =
      (witnessModificationComplementOpen h₀ h₁ hA hdet D hD).ι.opensRange := rfl
  rw [hR]
  exact witnessCrossingIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD x

theorem witnessOriginalRegularLog_disjoint (x : J.subscheme) :
    J.subschemeι x ∉ j.left.opensRange := by
  let i := witnessRegularDivisorInclusion.left
  have hh : Set.range J.subschemeι = Set.range i := by
    rw [Scheme.IdealSheafData.range_subschemeι,Scheme.Hom.support_ker,
      i.isClosedEmbedding.isClosed_range.closure_eq]
  obtain ⟨y,hy⟩ : J.subschemeι x ∈ Set.range i := hh ▸ Set.mem_range_self x
  exact hy ▸ witnessOriginalComplementInRegular_disjoint y

variable (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev hI := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev hT := witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD (hI h₀ h₁ hA hdet D hD hForm)
private abbrev hJ := witnessOriginalRegularLogBoundary_invertible
private abbrev F := Scheme.Modules.restrictAdjunction (k h₀ h₁ hA hdet D hD).left
private abbrev P := Scheme.Modules.pushforward (k h₀ h₁ hA hdet D hD).left
private abbrev e (q : ℕ) :=
  witnessCompactLogRestrictedToRegular h₀ h₁ hA hdet D hD (hI h₀ h₁ hA hdet D hD hForm) q

theorem witnessCompactLog_regularComplementAlgebraic (q : ℕ) :
    (F h₀ h₁ hA hdet D hD).homEquiv _ _ (e h₀ h₁ hA hdet D hD hForm q).hom ≫
      (P h₀ h₁ hA hdet D hD).map (cartierLogAlgebraicComplementMap j J.subschemeι q hJ witnessOriginalRegularLog_disjoint) ≫
      (Scheme.Modules.pushforwardComp j.left (k h₀ h₁ hA hdet D hD).left).hom.app (exteriorModuleSheaf U q) =
    cartierLogAlgebraicComplementMap (witnessRegularComplementIntoModification h₀ h₁ hA hdet D hD)
      (t h₀ h₁ hA hdet D hD).subschemeι q (hT h₀ h₁ hA hdet D hD hForm)
      (witnessCrossingIdeal_disjoint_regularComplement h₀ h₁ hA hdet D hD) := by
  let k₀ := k h₀ h₁ hA hdet D hD
  let : IsOpenImmersion (j ≫ k₀).left := inferInstanceAs (IsOpenImmersion (j.left ≫ k₀.left))
  exact cartierLogAlgebraicComplementMap_comp_openAdjunct k₀ j
    (t h₀ h₁ hA hdet D hD).subschemeι (hT h₀ h₁ hA hdet D hD hForm)
    J.subschemeι hJ (witnessCrossingIdeal_disjoint_regularComplement h₀ h₁ hA hdet D hD)
    witnessOriginalRegularLog_disjoint q (e h₀ h₁ hA hdet D hD hForm q).hom
    (witnessCompactLogRestrictedToRegular_comp_regular h₀ h₁ hA hdet D hD (hI h₀ h₁ hA hdet D hD hForm) q)

local instance logRegularComplementAmbientNonempty : Nonempty X.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance logRegularComplementAmbientIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance logRegularComplementRegularAmbientIntegral : IsIntegral X.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private abbrev π (W : Over complexBase) [IsIntegral W.left] [Smooth W.hom] :=
  StructureMorphism.holomorphicModuleDirectImage W
private abbrev Ω (q : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf U q
private abbrev η := (StructureMorphism.holomorphicModuleAnalytificationAdjunction X).unit
private abbrev σ := ModulePushforwardSquare.holomorphicModulePushforwardSquareIso j
private abbrev Ωa (q : ℕ) := exteriorModuleSheaf U q

def witnessOriginalComplementAnalyticFormUnit (q : ℕ) : Ωa q ⟶ (π U).obj (Ω q) :=
  (StructureMorphism.holomorphicModuleAnalytificationAdjunction U).unit.app (Ωa q) ≫
    (π U).map (Analytification.Term.analytifiedExteriorHolomorphicIso U q).hom

theorem witnessCompactLog_regularComplementAnalytic (q : ℕ) :
    (F h₀ h₁ hA hdet D hD).homEquiv _ _ (e h₀ h₁ hA hdet D hD hForm q).hom ≫
      (P h₀ h₁ hA hdet D hD).map
        (η.app (cartierLogModule X J.subschemeι q hJ) ≫
          (π X).map (analyticCartierLogComplementMap j J.subschemeι q hJ witnessOriginalRegularLog_disjoint) ≫
            σ.inv.app (Ω q)) ≫
      (Scheme.Modules.pushforwardComp j.left (k h₀ h₁ hA hdet D hD).left).hom.app ((π U).obj (Ω q)) =
    cartierLogAlgebraicComplementMap (witnessRegularComplementIntoModification h₀ h₁ hA hdet D hD)
      (t h₀ h₁ hA hdet D hD).subschemeι q (hT h₀ h₁ hA hdet D hD hForm)
      (witnessCrossingIdeal_disjoint_regularComplement h₀ h₁ hA hdet D hD) ≫
    (Scheme.Modules.pushforward (witnessRegularComplementIntoModification h₀ h₁ hA hdet D hD).left).map
      (witnessOriginalComplementAnalyticFormUnit q) := by
  let k₀ := k h₀ h₁ hA hdet D hD
  let : IsOpenImmersion (j ≫ k₀).left := inferInstanceAs (IsOpenImmersion (j.left ≫ k₀.left))
  exact cartierLogAnalyticComplementMap_comp_openAdjunct k₀ j
    (t h₀ h₁ hA hdet D hD).subschemeι (hT h₀ h₁ hA hdet D hD hForm)
    J.subschemeι hJ (witnessCrossingIdeal_disjoint_regularComplement h₀ h₁ hA hdet D hD)
    witnessOriginalRegularLog_disjoint q (e h₀ h₁ hA hdet D hD hForm q).hom
    (witnessCompactLogRestrictedToRegular_comp_regular h₀ h₁ hA hdet D hD (hI h₀ h₁ hA hdet D hD hForm) q)

#print axioms witnessCompactLog_regularComplementAlgebraic
#print axioms witnessCompactLog_regularComplementAnalytic

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
