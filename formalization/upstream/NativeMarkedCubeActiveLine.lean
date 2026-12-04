import MumfordUpstream.NativeMarkedCubeSpan
import MumfordUpstream.NativeMarkedSlotHodgeType

/-! # Varying the active Hodge line inside the projected cube -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingDecomposition.CM
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.QuaternionTriple
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

private abbrev markedHodge (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

variable (m : MarkedPeriod E) (B : CMKnownResults.CM.HodgeRealization (markedHodge m))
  {ε : TypeHodgeStructure.CMEmbeddingType K} (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)

private abbrev S := auxiliaryFactor B.abelianVariety R.abelianVariety
private abbrev P := auxiliaryProduct B.abelianVariety R.abelianVariety
private abbrev σK : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ

open Classical in
private def markedActiveSlot (l : Fin 3 → Emb E) (i : Fin 3) :
    (ℂ × ℂ) →ₗ[ℂ] Complexification ((S m B R (i.castAdd 2)).variety.rationalCohomology 1) :=
  (((sixfoldSlotComparison B R i).baseChange ℚ ℂ _ _).symm.toLinearMap).comp
    ((coordinates E).symm.toLinearMap.comp (LinearMap.single ℂ (fun _ : Emb E => ℂ × ℂ) (l i)))

private theorem orientedSlots_update (l : Fin 3 → Emb E) (σ : K →ₐ[ℚ] ℂ)
    (o : Bool) (x : Fin 3 → ℂ × ℂ) (i : Fin 3) (u : ℂ × ℂ) :
    Function.update (orientedMarkedAuxiliarySlots m B l ε R σ o x) (i.castAdd 2)
      (markedActiveSlot m B R l i u) =
      orientedMarkedAuxiliarySlots m B l ε R σ o (Function.update x i u) := by
  classical
  funext j
  fin_cases i <;> fin_cases j <;> rfl

/-- On the actual cup, varying only the active coordinate is a complex
linear map. Both elliptic factors and the other sextic labels stay fixed. -/
def nativeProjectedActiveWord (l : Fin 3 → Emb E) (σ : K →ₐ[ℚ] ℂ) (o : Bool)
    (x : Fin 3 → ℂ × ℂ) (i : Fin 3) :
    (ℂ × ℂ) →ₗ[ℂ] Complexification ((P m B R).variety.rationalCohomology 5) :=
  let C := complexNativeWord 4 (S m B R)
  let v := orientedMarkedAuxiliarySlots m B l ε R σ o x
  ((nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ).comp
    ((C.toLinearMap v (i.castAdd 2)).comp (markedActiveSlot m B R l i))

theorem nativeProjectedActiveWord_apply (l : Fin 3 → Emb E) (σ : K →ₐ[ℚ] ℂ) (o : Bool)
    (x : Fin 3 → ℂ × ℂ) (i : Fin 3) (v : ℂ × ℂ) :
    nativeProjectedActiveWord m B R l σ o x i v =
      (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
        (nativeH1ProductClass ℂ 4 (S m B R)
          (orientedMarkedAuxiliarySlots m B l ε R σ o (Function.update x i v))) := by
  classical
  simp only [nativeProjectedActiveWord, LinearMap.comp_apply]
  congr 1
  change complexNativeWord 4 (S m B R)
    (Function.update (orientedMarkedAuxiliarySlots m B l ε R σ o x) (i.castAdd 2)
      (markedActiveSlot m B R l i v)) = _
  rw [orientedSlots_update, complexNativeWord_apply]

#print axioms nativeProjectedActiveWord_apply

private def binaryCoordinates (w : Word) : Fin 3 → ℂ × ℂ :=
  fun i => Basis.finTwoProd ℂ (w i)

theorem projectedWord_eq_oriented_vectors
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (o : Bool) (w : Word) :
    projectedOrientedWord B R τ o w =
      (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
        (nativeH1ProductClass ℂ 4 (S m B R)
          (orientedMarkedAuxiliarySlots m B (fun i => orientedEmbedding τ (o,i)) ε R σK o (binaryCoordinates w))) := by
  unfold projectedOrientedWord
  congr 2

/-- Substituting either binary coordinate in the active line gives its
corresponding basis word in the same projected cohomology. -/
theorem nativeProjectedActiveWord_basis (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (o : Bool) (w : Word) (i : Fin 3) (j : Fin 2) :
    nativeProjectedActiveWord m B R (fun k => orientedEmbedding τ (o,k)) σK o
      (binaryCoordinates w) i (Basis.finTwoProd ℂ j) =
      projectedOrientedWord B R τ o (Function.update w i j) := by
  rw [nativeProjectedActiveWord_apply, projectedWord_eq_oriented_vectors m B R]
  have he : Function.update (binaryCoordinates w) i (Basis.finTwoProd ℂ j) =
      binaryCoordinates (Function.update w i j) := by
    funext k
    by_cases h : k = i
    · subst k
      simp [binaryCoordinates]
    · simp [binaryCoordinates, Function.update_of_ne h]
  rw [he]

/-- Varying the active line stays in the same actual normalized
complexified subspace, provided its binary words generate that
subspace. -/
theorem nativeProjectedActiveWord_mem_span (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (o : Bool) (w : Word) (i : Fin 3) (z : ℂ × ℂ) :
    nativeProjectedActiveWord m B R (fun k => orientedEmbedding τ (o,k)) σK o
      (binaryCoordinates w) i z ∈
      Submodule.span ℂ (Set.range fun ow : Bool × Word => projectedOrientedWord B R τ ow.1 ow.2) := by
  let Q := Submodule.span ℂ (Set.range fun ow : Bool × Word => projectedOrientedWord B R τ ow.1 ow.2)
  let L := nativeProjectedActiveWord m B R (fun k => orientedEmbedding τ (o,k)) σK o (binaryCoordinates w) i
  have h : Submodule.span ℂ (Set.range (Basis.finTwoProd ℂ)) ≤ Q.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change L (Basis.finTwoProd ℂ j) ∈ Q
    rw [show L (Basis.finTwoProd ℂ j) = projectedOrientedWord B R τ o (Function.update w i j) from
      nativeProjectedActiveWord_basis m B R τ o w i j]
    exact Submodule.subset_span (Set.mem_range_self (o,Function.update w i j))
  rw [(Basis.finTwoProd ℂ).span_eq] at h
  exact h Submodule.mem_top

#print axioms nativeProjectedActiveWord_mem_span

end

end Mumford.QuaternionHodgeStructure
