import MumfordUpstream.NativeMarkedAuxiliaryWords
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Tower

/-! # The full embedding bases of the sixfold and elliptic factors -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open Mumford.AbelianProducts

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]

private def uncurry {ι κ : Type*} : (ι → κ → ℂ) ≃ₗ[ℂ] (ι × κ → ℂ) where
  toFun f ij := f ij.1 ij.2
  invFun f i j := f (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def sixfoldCoordinates (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) :
    Complexification (B.abelianVariety.variety.rationalCohomology 1) ≃ₗ[ℂ] (Emb E × Fin 2 → ℂ) :=
  (realizationCoordinateEquiv H B).trans
    ((LinearEquiv.piCongrRight fun _ : Emb E => (Basis.finTwoProd ℂ).equivFun).trans uncurry)

/-- The basis of the actual sixfold first cohomology consisting of the
two marked coordinate vectors at every complex embedding. -/
def sixfoldEmbeddingBasis (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) :
    Basis (Emb E × Fin 2) ℂ (Complexification (B.abelianVariety.variety.rationalCohomology 1)) :=
  (Pi.basisFun ℂ (Emb E × Fin 2)).map (sixfoldCoordinates H B).symm

@[simp] theorem sixfoldEmbeddingBasis_apply (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (τ : Emb E) (j : Fin 2) :
    sixfoldEmbeddingBasis H B (τ,j) = markedSixfoldEigenvector H B τ j := by
  classical
  rw [sixfoldEmbeddingBasis, Basis.map_apply, Pi.basisFun_apply]
  apply (sixfoldCoordinates H B).injective
  rw [LinearEquiv.apply_symm_apply]
  ext ⟨σ,i⟩
  change (Pi.single (τ,j) (1 : ℂ) : Emb E × Fin 2 → ℂ) (σ,i) =
    (Basis.finTwoProd ℂ).equivFun (realizationCoordinateEquiv H B (markedSixfoldEigenvector H B τ j) σ) i
  rw [realizationCoordinateEquiv_apply, markedSixfoldEigenvector_coordinates]
  by_cases h : σ = τ
  · subst σ
    simp [Pi.single_apply, eq_comm]
  · simp [Pi.single_apply, h, Ne.symm h]

/-- The actual elliptic first cohomology has one basis vector at each
of the two quadratic embeddings. -/
def ellipticEmbeddingBasis (ε : TypeHodgeStructure.CMEmbeddingType K)
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure) :
    Basis (K →ₐ[ℚ] ℂ) ℂ (Complexification (R.abelianVariety.variety.rationalCohomology 1)) :=
  let e := (fieldComplexificationEquiv K).symm.trans (R.comparison.baseChange ℚ ℂ _ _)
  (Pi.basisFun ℂ (K →ₐ[ℚ] ℂ)).map e

theorem ellipticEmbeddingBasis_apply (ε : TypeHodgeStructure.CMEmbeddingType K)
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure) (σ : K →ₐ[ℚ] ℂ) (j : Fin 2) :
    ellipticEmbeddingBasis ε R (twoEllipticEmbeddings σ j) = markedEllipticEigenvector ε R σ j := by
  classical
  unfold ellipticEmbeddingBasis markedEllipticEigenvector embeddingVector
  rw [Basis.map_apply, LinearEquiv.trans_apply, Pi.basisFun_apply]

/-- The three sixfold factors have two coordinates at each sextic
embedding, and the two elliptic factors have one coordinate at each
quadratic embedding. -/
def auxiliaryEmbeddingIndex (E K : Type) [Field E] [Field K] [Algebra ℚ E] [Algebra ℚ K]
    (j : Fin 5) : Type :=
  Fin.append (fun _ : Fin 3 => Emb E × Fin 2) (fun _ : Fin 2 => K →ₐ[ℚ] ℂ) j

def auxiliaryEmbeddingBasis (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H)
    (ε : TypeHodgeStructure.CMEmbeddingType K)
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure) (j : Fin 5) :
    Basis (auxiliaryEmbeddingIndex E K j) ℂ
      (Complexification ((auxiliaryFactor B.abelianVariety R.abelianVariety j).variety.rationalCohomology 1)) := by
  refine Fin.cases (sixfoldEmbeddingBasis H B) (fun j => ?_) j
  refine Fin.cases (sixfoldEmbeddingBasis H B) (fun j => ?_) j
  refine Fin.cases (sixfoldEmbeddingBasis H B) (fun j => ?_) j
  refine Fin.cases (ellipticEmbeddingBasis ε R) (fun j => ?_) j
  exact Fin.cases (ellipticEmbeddingBasis ε R) (fun j => j.elim0) j

def auxiliarySexticLabels (u : ∀ j, auxiliaryEmbeddingIndex E K j) : Fin 3 → Emb E :=
  ![(u 0).1, (u 1).1, (u 2).1]

def auxiliaryQuadraticLabels [Algebra K E] [IsScalarTower ℚ K E]
    (u : ∀ j, auxiliaryEmbeddingIndex E K j) : Fin 5 → K →ₐ[ℚ] ℂ :=
  Fin.append (fun i => (auxiliarySexticLabels u i).comp (IsScalarTower.toAlgHom ℚ K E))
    ![u 3, u 4]

/-- The embedding criterion defining the distinct-label normalized
cube in multidegree one. -/
def auxiliaryEmbeddingLabelsCompatible [Algebra K E] [IsScalarTower ℚ K E]
    (u : ∀ j, auxiliaryEmbeddingIndex E K j) : Prop :=
  (∀ i : Fin 4, auxiliaryQuadraticLabels u i.castSucc = auxiliaryQuadraticLabels u (Fin.last 4)) ∧
    Function.Injective (auxiliarySexticLabels u)

/-- The full list of the three original labels and their conjugates. -/
def orientedEmbedding [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (i : Bool × Fin 3) : Emb E :=
  if i.1 then (τ i.2).restrictScalars ℚ else conjugateEmbedding ((τ i.2).restrictScalars ℚ)

private theorem conjugateEmbedding_ne (σ : K →ₐ[ℚ] ℂ) : conjugateEmbedding σ ≠ σ := by
  intro h
  obtain ⟨x, hx⟩ := TypeHodgeStructure.CMEmbeddingType.exists_positive_im σ
  have he := congrArg (fun ρ : K →ₐ[ℚ] ℂ => (ρ x).im) h
  change -(σ x).im = (σ x).im at he
  linarith

section Embeddings

variable [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

theorem restrict_orientedEmbedding (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (o : Bool) (i : Fin 3) :
    (orientedEmbedding τ (o,i)).comp (IsScalarTower.toAlgHom ℚ K E) =
      if o then IsScalarTower.toAlgHom ℚ K ℂ
      else conjugateEmbedding (IsScalarTower.toAlgHom ℚ K ℂ) := by
  ext x
  cases o
  · change (Complex.conjAe.restrictScalars ℚ) (τ i (algebraMap K E x)) =
      (Complex.conjAe.restrictScalars ℚ) (algebraMap K ℂ x)
    rw [(τ i).commutes x]
  · exact (τ i).commutes x

private theorem orientedEmbedding_injective (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) :
    Function.Injective (orientedEmbedding τ) := by
  rintro ⟨o,i⟩ ⟨r,j⟩ h
  have hq := congrArg (fun σ : Emb E => σ.comp (IsScalarTower.toAlgHom ℚ K E)) h
  rw [restrict_orientedEmbedding, restrict_orientedEmbedding] at hq
  have ho : o = r := by
    cases o <;> cases r
    · rfl
    · exact (conjugateEmbedding_ne (IsScalarTower.toAlgHom ℚ K ℂ) hq).elim
    · exact (conjugateEmbedding_ne (IsScalarTower.toAlgHom ℚ K ℂ) hq.symm).elim
    · rfl
  subst r
  apply congrArg (fun i => (o,i))
  apply τ.injective
  ext x
  cases o
  · have hc := congrArg conjugateEmbedding h
    have hx := congrArg (fun σ : Emb E => σ x) hc
    simp only [orientedEmbedding, Bool.false_eq_true, ite_false, conjugateEmbedding_involutive] at hx
    exact hx
  · exact congrArg (fun σ : Emb E => σ x) h

/-- The quadratic orientation and one of the three cubic positions
give every complex embedding of the compositum without repetitions. -/
def orientedEmbeddingEquiv (hK : finrank ℚ K = 2) (hE : finrank K E = 3)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) : (Bool × Fin 3) ≃ Emb E :=
  Equiv.ofBijective (orientedEmbedding τ) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨orientedEmbedding_injective τ, by
      change Fintype.card (Bool × Fin 3) = Fintype.card (E →ₐ[ℚ] ℂ)
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, AlgHom.card,
        ← Module.finrank_mul_finrank ℚ K E, hK, hE]⟩)

@[simp] theorem orientedEmbeddingEquiv_apply (hK : finrank ℚ K = 2) (hE : finrank K E = 3)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (i : Bool × Fin 3) :
    orientedEmbeddingEquiv hK hE τ i = orientedEmbedding τ i := rfl

/-- The two embeddings of the quadratic field in the prescribed order. -/
def quadraticOrientation (o : Bool) : K →ₐ[ℚ] ℂ :=
  if o then IsScalarTower.toAlgHom ℚ K ℂ else conjugateEmbedding (IsScalarTower.toAlgHom ℚ K ℂ)

theorem orientedEmbedding_restrict_quadratic (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (o : Bool) (i : Fin 3) :
    (orientedEmbedding τ (o,i)).comp (IsScalarTower.toAlgHom ℚ K E) = quadraticOrientation o :=
  restrict_orientedEmbedding τ o i

theorem quadraticOrientation_injective : Function.Injective (quadraticOrientation (K := K)) := by
  intro o r h
  cases o <;> cases r
  · rfl
  · exact (conjugateEmbedding_ne (IsScalarTower.toAlgHom ℚ K ℂ) h).elim
  · exact (conjugateEmbedding_ne (IsScalarTower.toAlgHom ℚ K ℂ) h.symm).elim
  · rfl

theorem quadraticOrientation_surjective (hK : finrank ℚ K = 2) :
    Function.Surjective (quadraticOrientation (K := K)) := by
  have hcard : Fintype.card Bool = Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_bool, AlgHom.card, hK]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨quadraticOrientation_injective, hcard⟩).2

/-- Three distinct compositum labels restricting to the same quadratic
embedding are a permutation of the three labels in that orientation. -/
theorem exists_orientation_permutation_of_labels (hK : finrank ℚ K = 2) (hE : finrank K E = 3)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (l : Fin 3 → Emb E) (hl : Function.Injective l)
    (σ : K →ₐ[ℚ] ℂ) (hσ : ∀ j, (l j).comp (IsScalarTower.toAlgHom ℚ K E) = σ) :
    ∃ (o : Bool) (π : Equiv.Perm (Fin 3)),
      quadraticOrientation o = σ ∧ l = fun j => orientedEmbedding τ (o,π j) := by
  obtain ⟨o,ho⟩ := quadraticOrientation_surjective hK σ
  let q (j : Fin 3) := (orientedEmbeddingEquiv hK hE τ).symm (l j)
  have hq (j : Fin 3) : orientedEmbedding τ (q j) = l j :=
    (orientedEmbeddingEquiv hK hE τ).apply_symm_apply (l j)
  have hfirst (j : Fin 3) : (q j).1 = o := by
    apply quadraticOrientation_injective (K := K)
    have he := restrict_orientedEmbedding τ (q j).1 (q j).2
    change (orientedEmbedding τ (q j)).comp (IsScalarTower.toAlgHom ℚ K E) =
      quadraticOrientation (q j).1 at he
    rw [hq, hσ] at he
    exact he.symm.trans ho.symm
  have hsecond : Function.Injective (fun j => (q j).2) := by
    intro i j h
    apply hl
    rw [← hq i, ← hq j]
    congr 1
    exact Prod.ext ((hfirst i).trans (hfirst j).symm) h
  let π : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun j => (q j).2)
    ⟨hsecond, (Finite.injective_iff_surjective (f := fun j => (q j).2)).mp hsecond⟩
  refine ⟨o,π,ho,?_⟩
  funext j
  rw [← hq j]
  congr 1
  exact Prod.ext (hfirst j) rfl

end Embeddings

#print axioms sixfoldEmbeddingBasis_apply
#print axioms orientedEmbeddingEquiv_apply
#print axioms exists_orientation_permutation_of_labels

end

end Mumford.QuaternionHodgeStructure
