import OAI.AlgebraicTopology.Duality.Poincare.CanonicalCapNaturality
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportDualCohomology
import OAI.AlgebraicTopology.Duality.Poincare.Manifold
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportColimit

/-! Poincaré duality identifies the kernel of restriction from a compact
complex manifold to an open with the annihilator of the compact-support
extension image. -/

namespace MumfordUpstream.CompactInteriorOrthogonality

open CategoryTheory TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportColimit
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open scoped Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev B (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev BC (X : TopCat.{0}) (n : ℕ) := compactSupportedCohomology Q X n

variable (d : ℕ) {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M]

/-- Canonical rational Poincaré pairing on a compact complex manifold. -/
def compactPairing (p q : ℕ) (hpq : p + q = 2 * d) :
    B (TopCat.of M) p →ₗ[ℚ] Module.Dual ℚ (B (TopCat.of M) q) :=
  ((CompactMeaning.complexManifoldOrdinaryCap d (M := M) q p (by omega)).hom.dualMap).comp
    (Evaluation.singularEvaluation Q (TopCat.of M) p)

def interiorExtension (U : Opens M) (q : ℕ) : BC (TopCat.of U) q ⟶ B (TopCat.of M) q :=
  compactSupportOpenExtension (X := TopCat.of M) U q ≫ compactSupportedCohomologyForget Q (TopCat.of M) q

/-- The compact-support extension image consists of classes vanishing on
some open neighborhood of the complement. This uses the actual compact
stages and excision of the pair. -/
theorem mem_interiorExtension_range_iff_exists_neighborhood_zero (U : Opens M) (q : ℕ)
    (a : B (TopCat.of M) q) :
    a ∈ (interiorExtension U q).hom.range ↔
      ∃ N : Opens M, (U : Set M)ᶜ ⊆ N ∧ subspaceCohomologyRestriction Q (TopCat.of M) N q a = 0 := by
  let X := TopCat.of M
  let i := Opens.inclusion' (X := X) U
  have stage (K : Compacts U) (c : relativeSingularCohomology Q (TopCat.of U) (K : Set U)ᶜ q) :
      interiorExtension U q (compactSupportCohomologyι Q (TopCat.of U) K q c) =
        relativeCohomologyInclusion Q X (openSupportImage (X := X) U K : Set M)ᶜ q
          ((compactSupportOpenStageIso (X := X) U K q).inv c) := by
    let e := compactSupportOpenStageIso (X := X) U K q
    let L := openSupportImage (X := X) U K
    let k := compactSupportedCohomologyForget Q X q
    let f := compactSupportCohomologyι Q (TopCat.of U) K q
    let g := compactSupportOpenExtension (X := X) U q
    let j := compactSupportCohomologyι Q X L q
    let t := relativeCohomologyInclusion Q X (L : Set M)ᶜ q
    have h₀ : f ≫ g = e.inv ≫ j := compactSupportCohomologyι_openExtension (X := X) U K q
    have h₁ : j ≫ k = t := compactSupportCohomologyι_forget Q X L q
    have h : (f ≫ g) ≫ k = e.inv ≫ t := by rw [h₀, Category.assoc, h₁]
    exact ConcreteCategory.congr_hom h c
  constructor
  · rintro ⟨c,rfl⟩
    obtain ⟨K,z,rfl⟩ := compactSupportedCohomology_exists_stage Q (TopCat.of U) q c
    let L := openSupportImage (X := X) U K
    let N : Opens M := ⟨(L : Set M)ᶜ,L.isCompact.isClosed.isOpen_compl⟩
    have hN : (U : Set M)ᶜ ⊆ (N : Set M) := by
      intro x hx
      rintro ⟨y,_,rfl⟩
      exact hx y.property
    refine ⟨N,hN,?_⟩
    rw [stage K z]
    exact LinearMap.mem_ker.mp
      ((relativeCohomology_range_inclusion Q X (N : Set M) q) ▸
        LinearMap.mem_range_self _ ((compactSupportOpenStageIso (X := X) U K q).inv z))
  · rintro ⟨N,hN,ha⟩
    have hs : (N : Set M)ᶜ ⊆ U := fun _ hx => by
      by_contra h
      exact hx (hN h)
    let K : Compacts U := ⟨i ⁻¹' (N : Set M)ᶜ, by
      apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
      change IsCompact (Subtype.val '' (Subtype.val ⁻¹' (N : Set M)ᶜ : Set U))
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hs]
      exact N.isOpen.isClosed_compl.isCompact⟩
    have hK : (openSupportImage (X := X) U K : Set M)ᶜ = (N : Set M) := by
      change (Subtype.val '' (Subtype.val ⁻¹' (N : Set M)ᶜ : Set U))ᶜ = _
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hs, compl_compl]
    have ha' : subspaceCohomologyRestriction Q X (openSupportImage (X := X) U K : Set M)ᶜ q a = 0 := by
      rw [hK]
      exact ha
    have hr := (relativeCohomology_range_inclusion Q X (openSupportImage (X := X) U K : Set M)ᶜ q).symm ▸
      LinearMap.mem_ker.mpr ha'
    obtain ⟨z,hz⟩ := hr
    let e := compactSupportOpenStageIso (X := X) U K q
    refine ⟨compactSupportCohomologyι Q (TopCat.of U) K q (e.hom z),?_⟩
    change interiorExtension U q (compactSupportCohomologyι Q (TopCat.of U) K q (e.hom z)) = a
    rw [stage K, e.hom_inv_id_apply]
    exact hz

/-- An open neighborhood on which restriction to the exceptional set is
injective in degree `q` identifies the compact-support extension image
with the kernel of restriction to that set. -/
theorem interiorExtension_range_eq_boundary_kernel (U : Opens M) (q : ℕ)
    (N : Opens M) (hN : (U : Set M)ᶜ ⊆ N)
    (hE : let e : TopCat.of ↥((U : Set M)ᶜ) ⟶ TopCat.of N :=
        TopCat.ofHom ⟨fun x => ⟨x.val,hN x.property⟩,continuous_subtype_val.subtype_mk _⟩
      Function.Injective (Functor.singularCohomologyPullback Q e q)) :
    (interiorExtension U q).hom.range =
      (subspaceCohomologyRestriction Q (TopCat.of M) (U : Set M)ᶜ q).hom.ker := by
  let X := TopCat.of M
  let E := (U : Set M)ᶜ
  have factor (T : Opens M) (hT : E ⊆ T) :
      let e : TopCat.of E ⟶ TopCat.of T :=
        TopCat.ofHom ⟨fun x => ⟨x.val,hT x.property⟩,continuous_subtype_val.subtype_mk _⟩
      subspaceCohomologyRestriction Q X E q =
        subspaceCohomologyRestriction Q X (T : Set M) q ≫ Functor.singularCohomologyPullback Q e q := by
    intro e
    have h := Functor.singularCohomologyPullback_comp Q e (subspaceInclusion X (T : Set M)) q
    exact h
  ext a
  rw [mem_interiorExtension_range_iff_exists_neighborhood_zero, LinearMap.mem_ker]
  constructor
  · rintro ⟨T,hT,ha⟩
    rw [factor T hT, ConcreteCategory.comp_apply, ha, map_zero]
  · intro ha
    refine ⟨N,hN,?_⟩
    apply hE
    rw [map_zero]
    exact (ConcreteCategory.congr_hom (factor N hN) a).symm.trans ha

theorem compactPairing_interiorExtension (U : Opens M) (p q : ℕ) (hpq : p + q = 2 * d)
    (a : B (TopCat.of M) p) (b : BC (TopCat.of U) q) :
    compactPairing d p q hpq a (interiorExtension U q b) =
      CompactSupportDualCohomology.compactSupportEvaluation d (M := U) p q hpq
        (Functor.singularCohomologyPullback Q (Opens.inclusion' (X := TopCat.of M) U) p a) b := by
  let X := TopCat.of M
  let V := TopCat.of U
  let j := Opens.inclusion' (X := X) U
  let c := compactSupportOpenExtension (X := X) U q
  let k := compactSupportedCohomologyForget Q X q
  let P := ComplexManifoldCap.complexManifoldCompactSupportCap d (M := M) q p (by omega)
  let R := ComplexManifoldCap.complexManifoldCompactSupportCap d (M := U) q p (by omega)
  let O := CompactMeaning.complexManifoldOrdinaryCap d (M := M) q p (by omega)
  have h₀ : k ≫ O = P := by
    let e := compactSupportedCohomologyIso Q X q
    have h : e.inv ≫ P = O :=
      CompactMeaning.ordinaryCap_eq_compactSupportCap d (M := M) q p (by omega)
    change e.hom ≫ O = P
    rw [← h, e.hom_inv_id_assoc]
  have h₁ : P (c b) = EvaluationNaturality.singularHomologyPushforward (R := ℚ) j p (R b) :=
    CanonicalCapNaturality.complexManifoldCompactSupportCap_open_apply d U q p (by omega) b
  change Evaluation.singularEvaluation Q X p a (O (k (c b))) =
    Evaluation.singularEvaluation Q V p (Functor.singularCohomologyPullback Q j p a) (R b)
  rw [← ConcreteCategory.comp_apply k O, h₀, h₁]
  exact (EvaluationNaturality.singularEvaluation_naturality Q j p a (R b)).symm

/-- Orthogonality to the actual compact-support extension range is equivalent
to vanishing on the open, with no smoothness required of its complement. -/
theorem restrict_eq_zero_iff_orthogonal_interior (U : Opens M) (p q : ℕ) (hpq : p + q = 2 * d)
    [SecondCountableTopology M] (a : B (TopCat.of M) p) :
    Functor.singularCohomologyPullback Q (Opens.inclusion' (X := TopCat.of M) U) p a = 0 ↔
      ∀ v ∈ (interiorExtension U q).hom.range, compactPairing d p q hpq a v = 0 := by
  let X := TopCat.of M
  let j := Opens.inclusion' (X := X) U
  let k := Functor.singularCohomologyPullback Q j p
  let P := CompactSupportDualCohomology.compactSupportEvaluation d (M := U) p q hpq
  constructor
  · intro ha v hv
    obtain ⟨b,rfl⟩ := hv
    rw [compactPairing_interiorExtension, ha, map_zero, LinearMap.zero_apply]
  · intro h
    let e := Manifold.complexManifoldPoincareDuality d (M := U) q p (by omega)
    let u := UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) (TopCat.of U) p
    apply u.injective
    apply LinearMap.ext
    intro z
    obtain ⟨b,rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective z
    change P (k a) b = u 0 (e.hom b)
    rw [← compactPairing_interiorExtension, map_zero, LinearMap.zero_apply]
    exact h _ ⟨b,rfl⟩

#print axioms compactPairing_interiorExtension
#print axioms restrict_eq_zero_iff_orthogonal_interior
#print axioms mem_interiorExtension_range_iff_exists_neighborhood_zero
#print axioms interiorExtension_range_eq_boundary_kernel

end
end MumfordUpstream.CompactInteriorOrthogonality
