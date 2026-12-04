import MumfordUpstream.NativeAuxiliarySlotIndependence
import MumfordUpstream.QuaternionActualExteriorSummand
import MumfordUpstream.EllipticLabelScalar

/-! # The marked sixfold and elliptic eigenvectors in actual H⁵ -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open Mumford.AbelianProducts
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {E L : Type} [Field E] [NumberField E] [Algebra ℚ E]
  [Field L] [NumberField L] [Algebra ℚ L] [NumberField.IsCMField L]

open Classical in
/-- The two actual coordinate words on a specified sixfold embedding
summand, in the ordered binary quaternion basis. -/
def markedSixfoldEigenvector (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (τ : Emb E) (i : Fin 2) :
    Complexification (B.abelianVariety.variety.rationalCohomology 1) :=
  (realizationCoordinateEquiv H B).symm (Pi.single τ (Basis.finTwoProd ℂ i))

open Classical in
/-- The marked word has the prescribed coordinate in its embedding and
zero coordinates in all other embeddings of the actual sixfold. -/
theorem markedSixfoldEigenvector_coordinates (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (τ : Emb E) (i : Fin 2) :
    realizationCoordinates E H B (markedSixfoldEigenvector H B τ i) =
      Pi.single τ (Basis.finTwoProd ℂ i) := by
  rw [← realizationCoordinateEquiv_apply]
  exact (realizationCoordinateEquiv H B).apply_symm_apply _

private theorem markedSixfoldEigenvector_linearIndependent (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (τ : Emb E) :
    LinearIndependent ℂ (markedSixfoldEigenvector H B τ) := by
  classical
  let f := LinearMap.single ℂ (fun _ : Emb E => ℂ × ℂ) τ
  have hf : Function.Injective f := by
    intro x y h
    have ht := congrFun h τ
    simpa only [f, LinearMap.single_apply, Pi.single_eq_same] using ht
  let L := (realizationCoordinateEquiv H B).symm.toLinearMap.comp f
  have hL : Function.Injective L := (realizationCoordinateEquiv H B).symm.injective.comp hf
  exact (Basis.finTwoProd ℂ).linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hL)

/-- The ordered pair of the selected quadratic embedding and its conjugate. -/
def twoEllipticEmbeddings (τ : L →ₐ[ℚ] ℂ) : Fin 2 → L →ₐ[ℚ] ℂ :=
  ![τ, conjugateEmbedding τ]

private theorem twoEllipticEmbeddings_injective (τ : L →ₐ[ℚ] ℂ) :
    Function.Injective (twoEllipticEmbeddings τ) := by
  have h : conjugateEmbedding τ ≠ τ := by
    intro he
    obtain ⟨z, hz⟩ := TypeHodgeStructure.CMEmbeddingType.exists_positive_im τ
    have hu := congrArg (fun x : L →ₐ[ℚ] ℂ => (x z).im) he
    change -(τ z).im = (τ z).im at hu
    linarith
  intro i j h'
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h h'.symm).elim
  · exact (h h').elim
  · rfl

/-- The two actual eigenvectors on the chosen quadratic elliptic factor,
using the prescribed embedding first and its conjugate second. -/
def markedEllipticEigenvector (ε : TypeHodgeStructure.CMEmbeddingType L)
    (A : CMKnownResults.CM.HodgeRealization ε.hodgeStructure) (τ : L →ₐ[ℚ] ℂ) (i : Fin 2) :
    Complexification (A.abelianVariety.variety.rationalCohomology 1) :=
  (A.comparison.baseChange ℚ ℂ _ _) (embeddingVector L (twoEllipticEmbeddings τ i))

open Classical in
omit [NumberField.IsCMField L] in
/-- Each marked elliptic class has coordinate one in its chosen embedding
and zero in the other embedding coordinates. -/
theorem markedEllipticEigenvector_coordinates (ε : TypeHodgeStructure.CMEmbeddingType L)
    (A : CMKnownResults.CM.HodgeRealization ε.hodgeStructure) (τ : L →ₐ[ℚ] ℂ)
    (i : Fin 2) (σ : L →ₐ[ℚ] ℂ) :
    Mumford.QuadraticCompanion.ellipticBettiEvaluation ε A σ (markedEllipticEigenvector ε A τ i) =
      (Pi.single (twoEllipticEmbeddings τ i) (1 : ℂ) : (L →ₐ[ℚ] ℂ) → ℂ) σ := by
  let E₀ := A.comparison.baseChange ℚ ℂ _ _
  change fieldComplexificationEquiv L (E₀.symm (E₀ (embeddingVector L (twoEllipticEmbeddings τ i)))) σ = _
  rw [E₀.symm_apply_apply, fieldComplexificationEquiv_embeddingVector]

/-- The marked conjugate coordinates of the realized quadratic structure
are linearly independent in actual first Betti cohomology. -/
theorem markedEllipticEigenvector_linearIndependent (ε : TypeHodgeStructure.CMEmbeddingType L)
    (A : CMKnownResults.CM.HodgeRealization ε.hodgeStructure) (τ : L →ₐ[ℚ] ℂ) :
    LinearIndependent ℂ (markedEllipticEigenvector ε A τ) := by
  classical
  let h := (fieldComplexificationEquiv L).symm.trans (A.comparison.baseChange ℚ ℂ _ _)
  let b := (Pi.basisFun ℂ (L →ₐ[ℚ] ℂ)).map h
  have he : markedEllipticEigenvector ε A τ = fun i => b (twoEllipticEmbeddings τ i) := by
    funext i
    dsimp only [markedEllipticEigenvector, embeddingVector, b, h]
    rw [Basis.map_apply, LinearEquiv.trans_apply, Pi.basisFun_apply]
  rw [he]
  exact b.linearIndependent.comp (twoEllipticEmbeddings τ) (twoEllipticEmbeddings_injective τ)

/-- The ordered factors of the actual auxiliary fivefold product. Each
of the first three uses its indicated sixfold embedding. The two
elliptic factors use the same chosen quadratic realization. -/
def markedAuxiliarySlotFamily (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (labels : Fin 3 → Emb E)
    (ε : TypeHodgeStructure.CMEmbeddingType L) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (τ : L →ₐ[ℚ] ℂ) (j : Fin 5) :
    Fin 2 → Complexification (((auxiliaryFactor B.abelianVariety R.abelianVariety j).variety).rationalCohomology 1) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · exact markedSixfoldEigenvector H B (labels 0)
  refine Fin.cases ?_ (fun j => ?_) j
  · exact markedSixfoldEigenvector H B (labels 1)
  refine Fin.cases ?_ (fun j => ?_) j
  · exact markedSixfoldEigenvector H B (labels 2)
  refine Fin.cases ?_ (fun j => ?_) j
  · exact markedEllipticEigenvector ε R τ
  exact Fin.cases (markedEllipticEigenvector ε R τ) (fun j => j.elim0) j

set_option maxHeartbeats 130000 in
/-- A sixfold slot uses only the embedding attached to that factor. -/
theorem markedAuxiliarySlotFamily_left_congr (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (labels labels' : Fin 3 → Emb E)
    (ε : TypeHodgeStructure.CMEmbeddingType L) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (τ : L →ₐ[ℚ] ℂ) (j : Fin 3) (l : Fin 2) (h : labels j = labels' j) :
    markedAuxiliarySlotFamily H B labels ε R τ (j.castAdd 2) l =
      markedAuxiliarySlotFamily H B labels' ε R τ (j.castAdd 2) l := by
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases hj with h₀ | h₁ | h₂
  · have e : j = 0 := Fin.ext h₀
    subst j
    exact congrArg (fun x => markedSixfoldEigenvector H B x l) h
  · have e : j = 1 := Fin.ext h₁
    subst j
    exact congrArg (fun x => markedSixfoldEigenvector H B x l) h
  · have e : j = 2 := Fin.ext h₂
    subst j
    exact congrArg (fun x => markedSixfoldEigenvector H B x l) h

set_option maxHeartbeats 350000 in
/-- The two elliptic slots are independent of the sixfold embeddings. -/
theorem markedAuxiliarySlotFamily_right_congr (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (labels labels' : Fin 3 → Emb E)
    (ε : TypeHodgeStructure.CMEmbeddingType L) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (τ : L →ₐ[ℚ] ℂ) (j : Fin 2) (l : Fin 2) :
    markedAuxiliarySlotFamily H B labels ε R τ (j.natAdd 3) l =
      markedAuxiliarySlotFamily H B labels' ε R τ (j.natAdd 3) l := by
  have hj : j.val = 0 ∨ j.val = 1 := by omega
  rcases hj with h₀ | h₁
  · have e : j = 0 := Fin.ext h₀
    subst j
    change markedEllipticEigenvector ε R τ l = markedEllipticEigenvector ε R τ l
    rfl
  · have e : j = 1 := Fin.ext h₁
    subst j
    change markedEllipticEigenvector ε R τ l = markedEllipticEigenvector ε R τ l
    rfl

/-- The eight marked binary words of one normalized-cube sector are
independent in the actual fifth Betti group. The two elliptic eigenlines
are selected by the final two entries of the word. -/
theorem actual_markedAuxiliaryWords_linearIndependent (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (labels : Fin 3 → Emb E)
    (ε : TypeHodgeStructure.CMEmbeddingType L) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (τ : L →ₐ[ℚ] ℂ) (e : Fin 2 → Fin 2) :
    LinearIndependent ℂ (fun w : Fin 3 → Fin 2 =>
      nativeH1ProductClass ℂ 4 (auxiliaryFactor B.abelianVariety R.abelianVariety)
        (fun j => markedAuxiliarySlotFamily H B labels ε R τ j (Fin.append w e j))) := by
  apply nativeAuxiliaryWord_linearIndependent
  intro j
  fin_cases j
  · exact markedSixfoldEigenvector_linearIndependent H B (labels 0)
  · exact markedSixfoldEigenvector_linearIndependent H B (labels 1)
  · exact markedSixfoldEigenvector_linearIndependent H B (labels 2)
  · exact markedEllipticEigenvector_linearIndependent ε R τ
  · exact markedEllipticEigenvector_linearIndependent ε R τ

#print axioms actual_markedAuxiliaryWords_linearIndependent

end

end Mumford.QuaternionHodgeStructure
