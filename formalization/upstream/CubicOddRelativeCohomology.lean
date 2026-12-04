import MumfordUpstream.CubicAmbientScalarCohomology
import MumfordUpstream.CubicAmbientSignHomotopy
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

/-! # Odd cohomology of the actual complement and the relative support group -/

namespace MumfordUpstream.CubicOddRelativeCohomology

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace Set
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientSignHomotopy
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Y := ambientTop
private abbrev e : Y ≅ Y := TopCat.isoOfHomeo ambientSignHomeomorphism
variable (U : Set Y) (hU : MapsTo e.hom U U)
private abbrev eU : TopCat.of U ⟶ TopCat.of U :=
  OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap e.hom hU
variable (K : Type) [Field K] [CharZero K] [Algebra ℚ K]

private abbrev C := ModuleCat.of K K
private abbrev δ := relativeCohomologyConnecting (C K) Y U 5
private abbrev i := relativeCohomologyInclusion (C K) Y U 6
private abbrev s := Functor.singularCohomologyPullback (C K) (eU U hU) 5
private abbrev t := relativeSingularCohomologyMap (C K) e.hom hU 6
private abbrev p := Functor.singularCohomologyPullback (C K) e.hom 6

/-- The minus eigenspace of the given endomorphism. -/
def negativeSubmodule {L V : Type*} [Ring L] [AddCommGroup V] [Module L V] (σ : V →ₗ[L] V) : Submodule L V :=
  LinearMap.ker (σ + LinearMap.id)

theorem mem_negativeSubmodule {L V : Type*} [Ring L] [AddCommGroup V] [Module L V] (σ : V →ₗ[L] V) (x : V) :
    x ∈ negativeSubmodule σ ↔ σ x = -x := by
  change σ x + x = 0 ↔ _
  exact (eq_neg_iff_add_eq_zero).symm

private theorem relativeToAmbient_square : i U K ≫ p K = t U hU K ≫ i U K := by
  change HomologicalComplex.homologyMap (relativeCochainInclusion (C K) Y U) 6 ≫
      HomologicalComplex.homologyMap (Functor.singularPullback (C K) e.hom) 6 =
    HomologicalComplex.homologyMap (relativeSingularCochainsMap (C K) e.hom hU) 6 ≫
      HomologicalComplex.homologyMap (relativeCochainInclusion (C K) Y U) 6
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun u => HomologicalComplex.homologyMap u 6) (relativeCochainInclusion_naturality (C K) e.hom hU).symm

private theorem δ_equivariant : δ U K ≫ t U hU K = s U hU K ≫ δ U K :=
  relativeCohomologyConnecting_naturality (C K) e.hom hU 5

private theorem δ_injective : Function.Injective (δ U K).hom := by
  have : Mono (δ U K) := (relativeCohomology_exact_subspace (C K) Y U 5).mono_g
    ((compactAmbientScalarBetti_five_isZero K).eq_zero_of_src _)
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

private theorem odd_relative_forget_zero {b : relativeSingularCohomology (C K) Y U 6}
    (hb : (t U hU K).hom b = -b) : (i U K).hom b = 0 := by
  have hp : p K = 𝟙 _ := (Homotopy.singularCohomologyPullback_eq (C K) ambientDeckSignHomotopy 6).symm.trans
    (Functor.singularCohomologyPullback_id (C K) Y 6)
  have h := ConcreteCategory.congr_hom (relativeToAmbient_square U hU K) b
  change (p K).hom ((i U K).hom b) = (i U K).hom ((t U hU K).hom b) at h
  rw [hb, map_neg, hp] at h
  change (i U K).hom b = -((i U K).hom b) at h
  have h₂ : (2 : K) • ((i U K).hom b) = 0 := (two_smul K _).trans ((eq_neg_iff_add_eq_zero).mp h)
  exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)

/-- The connecting map identifies the odd degree-five cohomology of any
sign-stable subspace of the compact ambient bundle with its odd relative
cohomology in degree six. -/
def compactAmbientOddRelativeEquiv : negativeSubmodule (s U hU K).hom ≃ₗ[K] negativeSubmodule (t U hU K).hom := by
  let f : negativeSubmodule (s U hU K).hom →ₗ[K] negativeSubmodule (t U hU K).hom :=
    ((δ U K).hom.domRestrict (negativeSubmodule (s U hU K).hom)).codRestrict (negativeSubmodule (t U hU K).hom) (fun a => by
      apply (mem_negativeSubmodule (t U hU K).hom _).2
      have h := ConcreteCategory.congr_hom (δ_equivariant U hU K) a.val
      change (t U hU K).hom ((δ U K).hom a.val) = (δ U K).hom ((s U hU K).hom a.val) at h
      exact h.trans ((congrArg (δ U K).hom ((mem_negativeSubmodule (s U hU K).hom _).1 a.property)).trans (map_neg _ _)))
  apply LinearEquiv.ofBijective f
  constructor
  · intro a b h
    apply Subtype.ext
    exact δ_injective U K (congrArg Subtype.val h)
  · intro b
    have hb := (mem_negativeSubmodule (t U hU K).hom _).1 b.property
    have hz := odd_relative_forget_zero U hU K hb
    have hker : b.val ∈ LinearMap.ker (i U K).hom := hz
    rw [← (relativeCohomology_exact_relative (C K) Y U 5).moduleCat_range_eq_ker] at hker
    obtain ⟨a, ha⟩ := hker
    have h := ConcreteCategory.congr_hom (δ_equivariant U hU K) a
    change (t U hU K).hom ((δ U K).hom a) = (δ U K).hom ((s U hU K).hom a) at h
    have ha' : (s U hU K).hom a = -a := δ_injective U K (by rw [map_neg, ha, ← h, ha, hb])
    exact ⟨⟨a, (mem_negativeSubmodule (s U hU K).hom _).2 ha'⟩, Subtype.ext ha⟩

private abbrev witnessOpen : Set Y := ambientComplement
private abbrev witnessSignMaps : MapsTo e.hom witnessOpen witnessOpen := fun x hx =>
  (ambientComplementSignHomeomorphism ⟨x, hx⟩).property

/-- The odd relative comparison for the explicit compact witness. -/
def compactCubicScalarOddRelativeEquiv : negativeSubmodule (s witnessOpen witnessSignMaps K).hom ≃ₗ[K]
    negativeSubmodule (t witnessOpen witnessSignMaps K).hom :=
  compactAmbientOddRelativeEquiv witnessOpen witnessSignMaps K

def compactCubicOddRelativeEquiv : negativeSubmodule (s witnessOpen witnessSignMaps ℚ).hom ≃ₗ[ℚ]
    negativeSubmodule (t witnessOpen witnessSignMaps ℚ).hom :=
  compactCubicScalarOddRelativeEquiv ℚ

#print axioms compactCubicOddRelativeEquiv
#print axioms compactCubicScalarOddRelativeEquiv
#print axioms compactAmbientOddRelativeEquiv

end

end MumfordUpstream.CubicOddRelativeCohomology
