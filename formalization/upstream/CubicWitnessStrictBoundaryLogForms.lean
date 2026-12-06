import MumfordUpstream.CubicWitnessCrossingLogForms
import MumfordUpstream.AlgebraicCartierRegularLogInclusion
import MumfordUpstream.SchemeImageRegularPrincipal

/-! The reduced exceptional divisor restricts to an effective Cartier
divisor on the actual compact strict cubic transform. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal AlgebraicExteriorModuleSheaf
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev X := witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD

local instance : IsClosedImmersion (J h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

def witnessStrictBoundaryIdeal : (X h₀ h₁ hA hdet D hD).IdealSheafData :=
  (E h₀ h₁ hA hdet D hD).comap (J h₀ h₁ hA hdet D hD)

theorem witnessStrictBoundaryIdeal_locallyRegularPrincipal (x : X h₀ h₁ hA hdet D hD) :
    ∃ U : (X h₀ h₁ hA hdet D hD).affineOpens, x ∈ U.1 ∧
      ∃ t : Γ(X h₀ h₁ hA hdet D hD, U.1), IsRegular t ∧
        (witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD).ideal U = Ideal.span {t} := by
  let m := M h₀ h₁ hA hdet D hD
  let j := J h₀ h₁ hA hdet D hD
  let I := E h₀ h₁ hA hdet D hD
  let p := witnessGlobalStrictParameter h₀ h₁ hA hdet D hD
  let : IsProper m.toBase := witnessCompactModification_proper h₀ h₁ hA hdet D hD
  let : IsLocallyNoetherian cubicAmbientScheme := LocallyOfFiniteType.isLocallyNoetherian cubicAmbientToComplex
  let : IsLocallyNoetherian m.globalModel := LocallyOfFiniteType.isLocallyNoetherian m.toBase
  let Z := pullback m.toBase (cubicDivisorToAmbient witnessCoefficients)
  let q : Z ⟶ m.globalModel := pullback.fst _ _
  let : IsClosedImmersion q := inferInstanceAs (IsClosedImmersion (pullback.fst m.toBase (cubicDivisorToAmbient witnessCoefficients)))
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian q
  let : QuasiCompact p := inferInstanceAs (QuasiCompact ((witnessGlobalRegularPullback h₀ h₁ hA hdet D hD).ι ≫ q))
  have hAway (y : (witnessGlobalRegularPullback h₀ h₁ hA hdet D hD).toScheme) : p y ∉ I.support := by
    change p y ∉ ((compactCubicCenterIdeal h₀ h₁ hA hdet D).comap m.toBase).radical.support
    rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap]
    change m.toBase (p y) ∉ ((compactCubicCenterIdeal h₀ h₁ hA hdet D).support : Set cubicAmbientScheme)
    rw [compactCubicCenterIdeal_support h₀ h₁ hA hdet D hD]
    exact y.property
  obtain ⟨V,hV,t,_,hI⟩ := witnessCompactExceptionalIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD (j x)
  let U : (X h₀ h₁ hA hdet D hD).affineOpens := ⟨j ⁻¹ᵁ V.1, V.2.preimage j⟩
  have hreg : IsRegular (j.app V.1 t) := isRegular_imageEquation_of_avoids_idealSupport p I hAway V t hI
  refine ⟨U,hV,j.app V.1 t,hreg,?_⟩
  change (I.comap j).ideal U = _
  rw [pullbackIdeal_preimage_affine I j V U le_rfl, hI, Ideal.map_span, Set.image_singleton, Scheme.Hom.appLE_eq_app]

theorem witnessStrictBoundaryHasRegularPrincipalImageIdeals :
    Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals
      (witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD).subschemeι := by
  intro x
  let I := witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD
  obtain ⟨U,hU,t,ht,hI⟩ := witnessStrictBoundaryIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD x
  refine ⟨U,hU,t,ht,?_⟩
  change RingHom.ker (I.subschemeι.app U.1).hom = Ideal.span {t}
  rwa [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]

theorem witnessStrictBoundaryIdeal_isInvertible :
    Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule
      (witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD).subschemeι) := by
  classical
  let L := Cartier.IdealBundle.Cycles.cartierIdealLineBundle _
    (witnessStrictBoundaryHasRegularPrincipalImageIdeals h₀ h₁ hA hdet D hD)
  choose U hU frame using L.locallyTrivial
  refine ⟨X h₀ h₁ hA hdet D hD,U,top_unique (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hU x⟩),?_⟩
  intro x
  exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (U x).ι).symm.app L.sheaf) ≪≫ Classical.choice (frame x)⟩

private abbrev strictOver : Over complexBase := Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)

def witnessStrictBoundaryLogForms (q : ℕ) : (X h₀ h₁ hA hdet D hD).Modules :=
  cartierLogModule (strictOver h₀ h₁ hA hdet D hD) (witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD).subschemeι q
    (witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD)

def witnessStrictRegularToLog (q : ℕ) : exteriorModuleSheaf (strictOver h₀ h₁ hA hdet D hD) q ⟶
    witnessStrictBoundaryLogForms h₀ h₁ hA hdet D hD q :=
  regularToCartierLogModule (strictOver h₀ h₁ hA hdet D hD)
    (witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD).subschemeι q
    (witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD)

#print axioms witnessStrictBoundaryIdeal_locallyRegularPrincipal
#print axioms witnessStrictBoundaryLogForms
#print axioms witnessStrictRegularToLog

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
