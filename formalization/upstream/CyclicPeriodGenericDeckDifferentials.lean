import MumfordUpstream.CyclicPeriodGenericDifferentialSections
import Mumford.CyclicPeriodEigenDifferentials

/-! Pullback by the actual deck morphism at the common generic point. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open PeriodFiniteChart
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

variable {b : CoverType} {p : IncidenceIndex → ℂ} {hp : Function.Injective p}
variable [Fact (Irreducible (coverPolynomial b p))]

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

local notation "C" => compactPeriodCurve b p hp
local notation "X" => compactPeriodOver b p hp
local notation "E" => CurveField b p
local notation "ξ" => compactPeriodGenericPoint b p hp

variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

local notation "δ" => (compactPeriodDeck b p hp ζ hζ).hom
local notation "D" => (compactPeriodDeckField b p ζ hζ).restrictScalars ℂ
local notation "α" => Spec.map (CommRingCat.ofHom (D).toRingHom)

theorem compactPeriodDeck_fixesGeneric : δ (genericPoint C) = genericPoint C := by
  have h := congrArg (fun f : Spec (.of E) ⟶ C => f (IsLocalRing.closedPoint E))
    (compactPeriodDeck_generic b p hp ζ hζ)
  change (ξ ≫ δ) (IsLocalRing.closedPoint E) = (α ≫ ξ) (IsLocalRing.closedPoint E) at h
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Spec_closedPoint,
    actualGeneric_closedPoint] at h
  exact h

theorem compactPeriodDeck_generic_mem_preimage {U : (C).Opens} (hU : genericPoint C ∈ U) :
    genericPoint C ∈ δ ⁻¹ᵁ U := by
  change δ (genericPoint C) ∈ U
  rw [compactPeriodDeck_fixesGeneric]
  exact hU

/-- Pulling a regular function back along the actual deck morphism and
then to the function field gives the literal Kummer field automorphism. -/
theorem genericSections_comp_deck {U : (C).Opens} (hU : genericPoint C ∈ U) :
    CommAlgCat.ofHom (Algebraic.Sheaves.sectionPullback
        (compactPeriodDeckOver b p hp ζ hζ).hom U) ≫
      genericSections (compactPeriodDeck_generic_mem_preimage ζ hζ hU) =
      genericSections hU ≫ CommAlgCat.ofHom (D).toAlgHom := by
  let W := δ ⁻¹ᵁ U
  let e := Scheme.ΓSpecIso (.of E)
  let hW := compactPeriodDeck_generic_mem_preimage ζ hζ hU
  let iW := actualGeneric_preimage (hp := hp) hW
  let iU := actualGeneric_preimage (hp := hp) hU
  let iα : (⊤ : (Spec (.of E)).Opens) ≤ α ⁻¹ᵁ ⊤ := by simp
  let xi := ξ
  let delta := δ
  let alpha := α
  have hδ := xi.appLE_comp_appLE delta U W ⊤ le_rfl iW
  have hα := alpha.appLE_comp_appLE xi U ⊤ ⊤ iU iα
  have hTop : alpha.appLE ⊤ ⊤ iα = alpha.appTop := by
    simp [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  have hEq {x y : Spec (.of E) ⟶ C} (hxy : x = y)
      (hx : ⊤ ≤ x ⁻¹ᵁ U) (hy : ⊤ ≤ y ⁻¹ᵁ U) :
      x.appLE U ⊤ hx = y.appLE U ⊤ hy := by
    subst y
    rfl
  have h : delta.app U ≫ xi.appLE W ⊤ iW = xi.appLE U ⊤ iU ≫ alpha.appTop := by
    rw [delta.app_eq_appLE, ← hTop]
    exact hδ.trans ((hEq (compactPeriodDeck_generic b p hp ζ hζ) _ _).trans hα.symm)
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  have he := congrArg (fun f => f ≫ e.hom) h
  have hNat : alpha.appTop ≫ e.hom = e.hom ≫ CommRingCat.ofHom (D).toRingHom :=
    Scheme.ΓSpecIso_naturality _
  have he' : delta.app U ≫ xi.appLE W ⊤ iW ≫ e.hom =
      xi.appLE U ⊤ iU ≫ e.hom ≫ CommRingCat.ofHom (D).toRingHom := by
    simpa only [Category.assoc, hNat] using he
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom he') x

/-- The same identity on raw regular forms uses the original section
pullback from the algebraic de Rham complex. -/
theorem genericRawOneForm_deck {U : (C).Opens} (hU : genericPoint C ∈ U)
    (a : ⋀[(sectionAlgebras ℂ X).obj (op U)]^1 Ω[(sectionAlgebras ℂ X).obj (op U)⁄ℂ]) :
    formsMap (genericSections (compactPeriodDeck_generic_mem_preimage ζ hζ hU)) 1
      (formsMap (CommAlgCat.ofHom (Algebraic.Sheaves.sectionPullback
        (compactPeriodDeckOver b p hp ζ hζ).hom U)) 1 a) =
      formsMap (CommAlgCat.ofHom (D).toAlgHom) 1 (formsMap (genericSections hU) 1 a) := by
  rw [← formsMap_comp, ← formsMap_comp, genericSections_comp_deck]

#print axioms genericSections_comp_deck
#print axioms genericRawOneForm_deck

end

end MumfordUpstream.CyclicPeriodCompactCurve
