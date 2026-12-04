import MumfordUpstream.GaussianWeierstrassSurjectivity
import Mumford.FiniteDirectImage
import OAI.AlgebraicGeometry.ComplexPoints.IntegralCharacters
import OAI.AlgebraicGeometry.ComplexPoints.IntegralTopology

/-! The finite Gaussian quotient on analytic points, including the
locus where the three roots of the cubic are repeated. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Cubic Mumford.CyclicPeriodField Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.FiniteDirectImage MumfordUpstream.GaussianWeierstrassPointQuotient
open MumfordUpstream.GaussianAuxiliaryCurves
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 5500

variable (p : IncidenceIndex → ℂ)

private abbrev A := OrderedAffineRing p
private abbrev B := WeierstrassOpenRing p

local instance : Algebra.FiniteType ℂ (B p) := by
  have hR : Algebra.FiniteType ℂ (WeierstrassRing p) := inferInstance
  have hB : Algebra.FiniteType (WeierstrassRing p) (B p) := RingHom.finiteType_algebraMap.mp
    (RingHom.finiteType_holdsForLocalizationAway (B p) (weierstrassDenominator p))
  exact hR.trans hB

private theorem affineSource_finiteType : Algebra.FiniteType ℂ (A p) := by
  let : Smooth (affineSchemeOver ℂ (A p)).hom := gaussianOrderedAffine_smooth p
  exact RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (inferInstance : LocallyOfFiniteType (affineSchemeOver ℂ (A p)).hom))

private theorem weierstrassOpenMap_isIntegral :
    (weierstrassOpenMapAlgHom p).toRingHom.IsIntegral := by
  letI := orderedWeierstrassAlgebra p
  exact (orderedAffine_isIntegral p).1

abbrev gaussianOrderedTop := schemeComplexPointsFunctor.obj (affineSchemeOver ℂ (A p))
abbrev gaussianWeierstrassTop := schemeComplexPointsFunctor.obj (affineSchemeOver ℂ (B p))

abbrev gaussianWeierstrassTopMap : gaussianOrderedTop p ⟶ gaussianWeierstrassTop p :=
  schemeComplexPointsFunctor.map (gaussianWeierstrassOpenMap p)

private theorem gaussianWeierstrassTopMap_formula :
    (gaussianWeierstrassTopMap p : gaussianOrderedTop p → gaussianWeierstrassTop p) =
      (affineSchemePointHomeomorph (B p)) ∘ affineComplexPoints.comap (weierstrassOpenMapAlgHom p) ∘
        (affineSchemePointHomeomorph (A p)).symm := by
  funext x
  obtain ⟨z, rfl⟩ := (affineSchemePointHomeomorph (A p)).surjective x
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  exact (affineSchemePointEquiv_comap (weierstrassOpenMapAlgHom p) z).symm

theorem gaussianWeierstrassTopMap_proper : IsProperMap (gaussianWeierstrassTopMap p) := by
  rw [gaussianWeierstrassTopMap_formula]
  exact (affineSchemePointHomeomorph (B p)).isProperMap.comp
    ((ComplexPoints.IntegralTopology.ClosednessConstruction.integral_comap_isProperMap
      (weierstrassOpenMapAlgHom p) (weierstrassOpenMap_isIntegral p)).comp
      (affineSchemePointHomeomorph (A p)).symm.isProperMap)

theorem gaussianWeierstrassTopMap_finiteFibres (x : gaussianWeierstrassTop p) :
    ((gaussianWeierstrassTopMap p) ⁻¹' ({x} : Set (gaussianWeierstrassTop p))).Finite := by
  letI := affineSource_finiteType p
  rw [gaussianWeierstrassTopMap_formula]
  have h := ComplexPoints.IntegralCharacters.ClosednessConstruction.integral_comap_finite_fiber
    (weierstrassOpenMapAlgHom p) (weierstrassOpenMap_isIntegral p)
    ((affineSchemePointHomeomorph (B p)).symm x)
  have he :
      (affineSchemePointHomeomorph (B p) ∘ affineComplexPoints.comap (weierstrassOpenMapAlgHom p) ∘
          (affineSchemePointHomeomorph (A p)).symm) ⁻¹' ({x} : Set (gaussianWeierstrassTop p)) =
        (affineSchemePointHomeomorph (A p)).symm ⁻¹'
          (affineComplexPoints.comap (weierstrassOpenMapAlgHom p) ⁻¹'
            {(affineSchemePointHomeomorph (B p)).symm x}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply]
    constructor
    · intro h
      exact ((affineSchemePointHomeomorph (B p)).symm_apply_apply _).symm.trans
        (congrArg (affineSchemePointHomeomorph (B p)).symm h)
    · intro h
      exact (congrArg (affineSchemePointHomeomorph (B p)) h).trans
        ((affineSchemePointHomeomorph (B p)).apply_symm_apply x)
  rw [he]
  exact h.preimage (affineSchemePointHomeomorph (A p)).symm.injective.injOn

/-- The full branch-free chart carries the quotient topology, even at
points with repeated roots. -/
theorem gaussianWeierstrassTopMap_isQuotientMap : Topology.IsQuotientMap (gaussianWeierstrassTopMap p) :=
  (gaussianWeierstrassTopMap_proper p).isClosedMap.isQuotientMap
    (gaussianWeierstrassTopMap_proper p).continuous
    (gaussianWeierstrassOpenMap_complexPoint_surjective p)

def orderedTopPoint (a : gaussianOrderedTop p) :=
  orderedPointOfCharacter p ((affineSchemePointEquiv (A p)).symm a)

/-- Orbit-constant locally constant rational functions descend uniquely
on each open of the actual Gaussian quotient chart. -/
theorem existsUnique_gaussianLocalSectionDescent (V : Opens (gaussianWeierstrassTop p))
    (φ : LocallyConstant ((Opens.map (gaussianWeierstrassTopMap p)).obj V) ℚ)
    (hφ : ∀ a b, SameOrbit (orderedTopPoint p a.val) (orderedTopPoint p b.val) → φ a = φ b) :
    ∃! ψ : LocallyConstant V ℚ, ∀ a : (Opens.map (gaussianWeierstrassTopMap p)).obj V,
      ψ ⟨gaussianWeierstrassTopMap p a.val, a.property⟩ = φ a := by
  let U := (Opens.map (gaussianWeierstrassTopMap p)).obj V
  let f : U → V := fun a => ⟨gaussianWeierstrassTopMap p a.val, a.property⟩
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨a, ha⟩ := gaussianWeierstrassOpenMap_complexPoint_surjective p y.val
    have ha' : a ∈ U := by
      change schemeComplexPoints.map (gaussianWeierstrassOpenMap p) a ∈ V
      exact ha ▸ y.property
    exact ⟨⟨a, ha'⟩, Subtype.ext ha⟩
  have hc : Continuous f := ((gaussianWeierstrassTopMap_proper p).continuous.comp continuous_subtype_val).subtype_mk _
  have hclosed : IsClosedMap f := by
    intro C hC
    obtain ⟨D, hD, rfl⟩ := isClosed_induced_iff.mp hC
    convert ((gaussianWeierstrassTopMap_proper p).isClosedMap D hD).preimage
      (continuous_subtype_val : Continuous (Subtype.val : V → gaussianWeierstrassTop p)) using 1
    ext y
    constructor
    · rintro ⟨a, ha, hy⟩
      exact ⟨a.val, ha, congrArg Subtype.val hy⟩
    · rintro ⟨a, ha, hy⟩
      have ha' : a ∈ U := by
        change gaussianWeierstrassTopMap p a ∈ V
        exact hy ▸ y.property
      exact ⟨⟨a, ha'⟩, ha, Subtype.ext hy⟩
  have hq := hclosed.isQuotientMap hc hf
  have hf' := hf
  choose s hs using hf'
  let ψ₀ := fun y => φ (s y)
  have he (a : U) : ψ₀ (f a) = φ a := hφ _ _
    ((gaussianWeierstrassOpenMap_complexPoint_eq_iff p _ _).mp (congrArg Subtype.val (hs (f a))))
  let : TopologicalSpace ℚ := ⊥
  let : DiscreteTopology ℚ := ⟨rfl⟩
  let ψ : LocallyConstant V ℚ := ⟨ψ₀, (IsLocallyConstant.iff_continuous _).mpr
    (hq.continuous_iff.mpr (φ.continuous.congr (fun a => (he a).symm)))⟩
  refine ⟨ψ, he, fun z hz => LocallyConstant.ext (fun y => ?_)⟩
  obtain ⟨a, rfl⟩ := hf y
  exact (hz a).trans (he a).symm

local instance : T2Space (gaussianOrderedTop p) :=
  (affineSchemePointHomeomorph (A p)).symm.isEmbedding.t2Space

/-- The native pushforward on the actual finite (possibly ramified)
chart computes its source's rational sheaf cohomology in every degree. -/
def gaussianFiniteDirectImageCohomology (n : ℤ) :
    rationalSheafCohomology (gaussianWeierstrassTop p) n
      ((rationalSheafPushforward (gaussianWeierstrassTopMap p)).obj
        (constantRationalSheaf (gaussianOrderedTop p))) ≅
    rationalSheafCohomology (gaussianOrderedTop p) n (constantRationalSheaf (gaussianOrderedTop p)) :=
  finitePushforward_cohomologyIso (gaussianWeierstrassTopMap p)
    (gaussianWeierstrassTopMap_proper p).isClosedMap (gaussianWeierstrassTopMap_finiteFibres p) n

#print axioms gaussianWeierstrassTopMap_isQuotientMap
#print axioms existsUnique_gaussianLocalSectionDescent
#print axioms gaussianFiniteDirectImageCohomology

end

end MumfordUpstream.GaussianWeierstrassScheme
