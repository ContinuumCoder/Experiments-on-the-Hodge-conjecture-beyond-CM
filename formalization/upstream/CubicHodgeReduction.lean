import MumfordUpstream.CubicProjectiveTopology
import Mumford.CubicPoleComparison
import Mumford.DeligneIntersectionNaturality

/-! # The Hodge vanishing reduction on the compact witness

The source of the comparison is the complexification of the actual
rational intersection cohomology of the glued cubic. An injective
filtered comparison with pole numerators lying in the two local jet
kernels implies the vanishing of its odd third Hodge filtration piece.
The cohomology map is induced by the sign homeomorphism of the compact pair.
-/

namespace MumfordUpstream.CubicProjectiveTopology

noncomputable section

open Mumford.Cubic
open Mumford.PointDirectImage
open CategoryTheory TopologicalSpace
open scoped TensorProduct

abbrev ComplexWitnessIH4 := ℂ ⊗[ℚ] compactWitnessIH4

private abbrev signOnCompact : compactWitnessTop ≅ compactWitnessTop :=
  TopCat.isoOfHomeo compactWitnessInvolution

private abbrev regularTop := (Opens.toTopCat compactWitnessTop).obj compactWitnessRegularOpen

private abbrev signOnRegular : regularTop ≅ regularTop :=
  TopCat.isoOfHomeo compactWitnessRegularInvolution

theorem compactWitnessSignCompactHom_square :
    signOnCompact.hom ≫ signOnCompact.hom = 𝟙 compactWitnessTop := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  exact compactWitnessInvolution_involutive

theorem compactWitnessSignRegularHom_square :
    signOnRegular.hom ≫ signOnRegular.hom = 𝟙 regularTop := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (compactWitnessInvolution_involutive x.val)

/-- The degree-four rational IH map induced by the two sign homeomorphisms. -/
def compactWitnessSignIH4 : compactWitnessIH4 ≃ₗ[ℚ] compactWitnessIH4 :=
  Mumford.DeligneIntersectionComplex.rationalIntersectionCohomologyHomeomorphism
    compactWitnessRegularInclusion compactWitnessRegularInclusion
    compactWitnessRegularInclusion_isOpenEmbedding compactWitnessRegularInclusion_isOpenEmbedding
    signOnRegular signOnCompact
    compactWitnessRegularInclusion_equivariant.symm 4 4

theorem compactWitnessSignIH4_involutive : Function.Involutive compactWitnessSignIH4 :=
  Mumford.DeligneIntersectionComplex.rationalIntersectionCohomologyHomeomorphism_involutive
    compactWitnessRegularInclusion compactWitnessRegularInclusion_isOpenEmbedding signOnRegular signOnCompact
    compactWitnessRegularInclusion_equivariant.symm compactWitnessSignRegularHom_square
    compactWitnessSignCompactHom_square 4 4

def compactWitnessSignComplexIH4 : Module.End ℂ ComplexWitnessIH4 :=
  compactWitnessSignIH4.toLinearMap.baseChange ℂ

theorem compactWitnessSignComplexIH4_involutive : Function.Involutive compactWitnessSignComplexIH4 := by
  have h : compactWitnessSignIH4.toLinearMap.comp compactWitnessSignIH4.toLinearMap = LinearMap.id :=
    LinearMap.ext compactWitnessSignIH4_involutive
  have hc := congrArg (LinearMap.baseChange ℂ) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hc
  exact LinearMap.congr_fun hc

def compactWitnessOddIH4 : Submodule ℂ ComplexWitnessIH4 :=
  (compactWitnessSignComplexIH4 + LinearMap.id).ker

/-- The projector onto the negative eigenspace of the sign. -/
def compactWitnessOddProjector : Module.End ℂ ComplexWitnessIH4 :=
  (1 / 2 : ℂ) • (LinearMap.id - compactWitnessSignComplexIH4)

theorem compactWitnessOddProjector_range : compactWitnessOddProjector.range = compactWitnessOddIH4 := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change compactWitnessSignComplexIH4 ((1 / 2 : ℂ) • (x - compactWitnessSignComplexIH4 x)) +
      (1 / 2 : ℂ) • (x - compactWitnessSignComplexIH4 x) = 0
    have h : compactWitnessSignComplexIH4 (x - compactWitnessSignComplexIH4 x) =
        -(x - compactWitnessSignComplexIH4 x) := by
      rw [map_sub, compactWitnessSignComplexIH4_involutive x, neg_sub]
    rw [map_smul, h, ← smul_add, neg_add_cancel, smul_zero]
  · intro x hx
    have h : compactWitnessSignComplexIH4 x + x = 0 := LinearMap.mem_ker.mp hx
    refine ⟨x, ?_⟩
    change (1 / 2 : ℂ) • (x - compactWitnessSignComplexIH4 x) = x
    rw [eq_neg_of_add_eq_zero_left h, sub_neg_eq_add, ← two_smul ℂ x, smul_smul]
    norm_num

def oddNumeratorFromCoordinates (v : Fin 10 → ℂ) : OddNumerator ℂ :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9⟩

private theorem poleCoordinates_eq_zero (v : Fin 10 → ℂ)
    (h₀ : (oddNumeratorFromCoordinates v).firstJet 0 0 0 0 = 0)
    (h₁ : (oddNumeratorFromCoordinates v).firstJet (-5) 1 0 (-1) = 0) : v = 0 := by
  obtain ⟨ha₀, ha₁, ha₂, hb₀, hb₁, hb₂, hc₀, hc₁, hd₀, hd₁⟩ :=
    (oddNumeratorFromCoordinates v).coefficients_eq_zero_of_jets (by norm_num) h₀ h₁
  funext i
  fin_cases i <;> assumption

/-- The two local jet maps suffice for the odd Hodge vanishing on the
actual compact model, once the injective filtered comparison is given. -/
theorem compactWitness_odd_filtration_zero_of_pole_comparison
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (poles : (F 3 ⊓ compactWitnessOddIH4 : Submodule ℂ ComplexWitnessIH4) →ₗ[ℂ] (Fin 10 → ℂ))
    (hinj : Function.Injective poles)
    (h₀ : ∀ a, (oddNumeratorFromCoordinates (poles a)).firstJet 0 0 0 0 = 0)
    (h₁ : ∀ a, (oddNumeratorFromCoordinates (poles a)).firstJet (-5) 1 0 (-1) = 0) :
    F 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  let v : (F 3 ⊓ compactWitnessOddIH4 : Submodule ℂ ComplexWitnessIH4) := ⟨a, ha⟩
  have hv : poles v = 0 := poleCoordinates_eq_zero _ (h₀ v) (h₁ v)
  have hz : v = 0 := hinj (hv.trans (map_zero _).symm)
  change a = 0
  exact congrArg Subtype.val hz

/-- In the filtered comparison it suffices that the two local numerators
map to zero in the indicated point direct images. The jet conditions
then follow from the dimension and annihilation properties of those maps. -/
theorem compactWitness_odd_filtration_zero_of_point_maps
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (poles : (F 3 ⊓ compactWitnessOddIH4 : Submodule ℂ ComplexWitnessIH4) →ₗ[ℂ] (Fin 10 → ℂ))
    (hinj : Function.Injective poles) {H : Fin 2 → Type}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    (G : ∀ i, ℤ → Submodule ℂ (H i)) (hG : ∀ i, Antitone (G i))
    (h5 : ∀ i, G i 5 = ⊥) [∀ i, FiniteDimensional ℂ (G i 4)]
    (h4 : ∀ i, Module.finrank ℂ (G i 4) = 4)
    (q : ∀ i, originIdeal ℂ →ₗ[ℂ] level (G i) 1) (hq : ∀ i, Function.Surjective (q i))
    (hz : ∀ i, q i (coveringLinearCoordinate ℂ) = 0)
    (hsq : ∀ i (a : originIdeal ℂ), (a : JetPolynomial ℂ) ∈ originIdeal ℂ ^ 2 → q i a = 0)
    (h₀ : ∀ a, ∃ m : (oddNumeratorFromCoordinates (poles a)).translatedPolynomial 0 0 0 0 ∈ originIdeal ℂ,
      q 0 ⟨_, m⟩ = 0)
    (h₁ : ∀ a, ∃ m : (oddNumeratorFromCoordinates (poles a)).translatedPolynomial (-5) 1 0 (-1) ∈ originIdeal ℂ,
      q 1 ⟨_, m⟩ = 0) :
    F 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  have ker (i : Fin 2) : (q i).ker = jetVanishingSubmodule ℂ :=
    pointLevelOne_kernel_of_annihilation (G i) (hG i) (h5 i) (h4 i) (q i) (hq i) (hz i) (hsq i)
  apply compactWitness_odd_filtration_zero_of_pole_comparison F poles hinj
  · intro a
    obtain ⟨m, hm⟩ := h₀ a
    have hjet := ker 0 ▸ LinearMap.mem_ker.mpr hm
    exact ((oddNumeratorFromCoordinates (poles a)).translatedPolynomial_mem_jetVanishingIdeal
      0 0 0 0).mp hjet
  · intro a
    obtain ⟨m, hm⟩ := h₁ a
    have hjet := ker 1 ▸ LinearMap.mem_ker.mpr hm
    exact ((oddNumeratorFromCoordinates (poles a)).translatedPolynomial_mem_jetVanishingIdeal
      (-5) 1 0 (-1)).mp hjet

/-- The point comparisons can be stated before taking the monodromy
cokernel. Strictness, the third filtered dimensions, and vanishing of
the fourth piece give exactly the two point quotients used globally. -/
theorem compactWitness_odd_filtration_zero_of_milnor_comparisons
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (poles : (F 3 ⊓ compactWitnessOddIH4 : Submodule ℂ ComplexWitnessIH4) →ₗ[ℂ] (Fin 10 → ℂ))
    (hinj : Function.Injective poles) {H : Fin 2 → Type}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    (G : ∀ i, ℤ → Submodule ℂ (H i)) (hG : ∀ i, Antitone (G i)) (N : ∀ i, Module.End ℂ (H i))
    (h4 : ∀ i, G i 4 = ⊥) [∀ i, FiniteDimensional ℂ (G i 3)]
    (h3 : ∀ i, Module.finrank ℂ (G i 3) = 4)
    (hstrict : ∀ i, (N i).range ⊓ G i 3 = (G i 4).map (N i))
    (q : ∀ i, originIdeal ℂ →ₗ[ℂ] level (monodromyQuotientFiltration (G i) (N i)) 1)
    (hq : ∀ i, Function.Surjective (q i)) (hz : ∀ i, q i (coveringLinearCoordinate ℂ) = 0)
    (hsq : ∀ i (a : originIdeal ℂ), (a : JetPolynomial ℂ) ∈ originIdeal ℂ ^ 2 → q i a = 0)
    (h₀ : ∀ a, ∃ m : (oddNumeratorFromCoordinates (poles a)).translatedPolynomial 0 0 0 0 ∈ originIdeal ℂ,
      q 0 ⟨_, m⟩ = 0)
    (h₁ : ∀ a, ∃ m : (oddNumeratorFromCoordinates (poles a)).translatedPolynomial (-5) 1 0 (-1) ∈ originIdeal ℂ,
      q 1 ⟨_, m⟩ = 0) : F 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  let Gq (i : Fin 2) := monodromyQuotientFiltration (G i) (N i)
  let e (i : Fin 2) : G i 3 ≃ₗ[ℂ] Gq i 4 := monodromyQuotientFiltration_fourEquiv (N i) (h4 i) (hstrict i)
  let (i : Fin 2) : FiniteDimensional ℂ (Gq i 4) := FiniteDimensional.of_surjective (e i).toLinearMap (e i).surjective
  exact compactWitness_odd_filtration_zero_of_point_maps F poles hinj Gq
    (fun i => monodromyQuotientFiltration_antitone (G i) (N i) (hG i))
    (fun i => monodromyQuotientFiltration_five (N i) (h4 i))
    (fun i => (e i).finrank_eq.symm.trans (h3 i)) q hq hz hsq h₀ h₁

/-- Conjugation from the rational structure on the compact witness. -/
def witnessConjugation : ComplexWitnessIH4 →ₗ[ℚ] ComplexWitnessIH4 :=
  TensorProduct.map (Complex.conjAe.toLinearMap.restrictScalars ℚ) LinearMap.id

theorem witnessConjugation_involutive : Function.Involutive witnessConjugation := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [witnessConjugation, TensorProduct.map_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- All the odd weight-four cohomology lies in bidegree `(2,2)` if its third
filtration step vanishes. The pieces of the pure Hodge structure are indexed
by the first Hodge degree, and conjugation is the one on this rational IH. -/
theorem compactWitness_odd_is_diagonal_of_filtration_zero
    (F G : ℤ → Submodule ℂ ComplexWitnessIH4)
    (hdecomp : ⨆ p, G p = compactWitnessOddIH4)
    (hF : ∀ p : ℤ, 3 ≤ p → G p ≤ F 3)
    (hconj : ∀ (p : ℤ) (x : ComplexWitnessIH4), x ∈ G p → witnessConjugation x ∈ G (4 - p))
    (hvan : F 3 ⊓ compactWitnessOddIH4 = ⊥) :
    compactWitnessOddIH4 = G 2 := by
  have hodd (p : ℤ) : G p ≤ compactWitnessOddIH4 := by
    rw [← hdecomp]
    exact le_iSup G p
  have hup (p : ℤ) (hp : 3 ≤ p) : G p ≤ ⊥ := by
    rw [← hvan]
    exact le_inf (hF p hp) (hodd p)
  refine le_antisymm (?_ : compactWitnessOddIH4 ≤ G 2) (hodd 2)
  rw [← hdecomp]
  apply iSup_le
  intro p
  rcases lt_trichotomy p 2 with hp | rfl | hp
  · intro x hx
    have hzero : witnessConjugation x = 0 := hup (4 - p) (by omega) (hconj p x hx)
    have hz : x = 0 := witnessConjugation_involutive.injective (hzero.trans (map_zero _).symm)
    rw [hz]
    exact (G 2).zero_mem
  · exact le_rfl
  · exact (hup p (by omega)).trans bot_le

end

end MumfordUpstream.CubicProjectiveTopology
