import MumfordUpstream.QuaternionActualExteriorCircle

/-! The three chosen embedding summands in the complexified first cohomology
of the actual auxiliary sixfold and their eight-dimensional exterior image. -/

namespace Mumford.QuaternionHodgeStructure

open Module Mumford.DistinctLabelExterior
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM EmbeddingDecomposition.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E]

/-- The original binary realization is a linear equivalence on the actual
degree-one cohomology of the abelian variety. -/
def realizationCoordinateEquiv (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) :
    Complexification (B.abelianVariety.variety.rationalCohomology 1) ≃ₗ[ℂ] (Emb E → ℂ × ℂ) :=
  (B.comparison.symm.baseChange ℚ ℂ _ _).trans (coordinates E)

theorem realizationCoordinateEquiv_apply (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (v : Complexification (B.abelianVariety.variety.rationalCohomology 1)) :
    realizationCoordinateEquiv H B v = realizationCoordinates E H B v := rfl

private def selectCoordinates (labels : Fin 3 → Emb E) : (Emb E → ℂ × ℂ) →ₗ[ℂ] (Fin 3 → ℂ × ℂ) where
  toFun u := u ∘ labels
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Classical in
private def insertCoordinates (labels : Fin 3 → Emb E) : (Fin 3 → ℂ × ℂ) →ₗ[ℂ] (Emb E → ℂ × ℂ) where
  toFun u σ := if σ ∈ Set.range labels then u (Function.invFun labels σ) else 0
  map_add' u v := by
    funext σ
    change (if σ ∈ Set.range labels then (u + v) (Function.invFun labels σ) else 0) =
      (if σ ∈ Set.range labels then u (Function.invFun labels σ) else 0) +
        (if σ ∈ Set.range labels then v (Function.invFun labels σ) else 0)
    by_cases h : σ ∈ Set.range labels <;> simp only [h, ↓reduceIte, Pi.add_apply, add_zero]
  map_smul' a u := by
    funext σ
    change (if σ ∈ Set.range labels then (a • u) (Function.invFun labels σ) else 0) =
      a • (if σ ∈ Set.range labels then u (Function.invFun labels σ) else 0)
    by_cases h : σ ∈ Set.range labels <;> simp only [h, ↓reduceIte, Pi.smul_apply, smul_zero]

/-- The selected ambient summands are embedded by extension by zero in the
actual H¹ coordinates. -/
def insertSelectedH1 (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (labels : Fin 3 → Emb E) :
    (Fin 3 → ℂ × ℂ) →ₗ[ℂ] Complexification (B.abelianVariety.variety.rationalCohomology 1) :=
  (realizationCoordinateEquiv H B).symm.toLinearMap.comp (insertCoordinates labels)

/-- Restriction to the three embeddings is the left inverse. -/
def selectH1 (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (labels : Fin 3 → Emb E) :
    Complexification (B.abelianVariety.variety.rationalCohomology 1) →ₗ[ℂ] (Fin 3 → ℂ × ℂ) :=
  (selectCoordinates labels).comp (realizationCoordinateEquiv H B).toLinearMap

theorem selectH1_comp_insertSelectedH1 (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (labels : Fin 3 → Emb E) (hlabels : Function.Injective labels) :
    (selectH1 H B labels).comp (insertSelectedH1 H B labels) = LinearMap.id := by
  classical
  apply LinearMap.ext
  intro x
  funext i
  change selectCoordinates labels ((realizationCoordinateEquiv H B) ((realizationCoordinateEquiv H B).symm
    (insertCoordinates labels x))) i = x i
  rw [LinearEquiv.apply_symm_apply]
  change (if labels i ∈ Set.range labels then x (Function.invFun labels (labels i)) else 0) = x i
  simp [Function.leftInverse_invFun hlabels i]

/-- The three-label exterior wedge in the actual sixfold embeds a rank-eight
space. The left inverse is induced by restriction of embedding coordinates. -/
theorem linearIndependent_actual_selected_wedges (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (labels : Fin 3 → Emb E) (hlabels : Function.Injective labels)
    (b : Basis (Fin 6) ℂ (Fin 3 → ℂ × ℂ)) :
    LinearIndependent ℂ (fun w : Fin 3 → Fin 2 => exteriorPower.ιMulti ℂ 3
      (fun j => insertSelectedH1 H B labels (b (splitIndex j (w j))))) := by
  let i := insertSelectedH1 H B labels
  let p := selectH1 H B labels
  have hLeft : Function.LeftInverse (exteriorPower.map 3 p) (exteriorPower.map 3 i) := by
    intro x
    change ((exteriorPower.map 3 p).comp (exteriorPower.map 3 i)) x = x
    rw [← exteriorPower.map_comp, selectH1_comp_insertSelectedH1 H B labels hlabels, exteriorPower.map_id]
    rfl
  have h := (linearIndependent_distinctLabelWedge b).map' (exteriorPower.map 3 i)
    (LinearMap.ker_eq_bot.mpr hLeft.injective)
  simpa [Function.comp_def, distinctLabelWedge, exteriorPower.map_apply_ιMulti, i] using h

private def coordinateIndex : (Fin 3 × Fin 2) ≃ Fin 6 := finProdFinEquiv

private theorem coordinateIndex_apply (i : Fin 3) (j : Fin 2) : coordinateIndex (i,j) = splitIndex i j := by
  apply Fin.ext
  change (j : ℕ) + 2 * (i : ℕ) = 2 * (i : ℕ) + (j : ℕ)
  omega

private def selectedScalarCoordinates : (Fin 3 → ℂ × ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ) where
  toFun v k := if (coordinateIndex.symm k).2 = 0 then (v (coordinateIndex.symm k).1).1 else (v (coordinateIndex.symm k).1).2
  invFun f i := (f (coordinateIndex (i,0)), f (coordinateIndex (i,1)))
  left_inv v := by funext i; ext <;> simp
  right_inv f := by
    funext k
    obtain ⟨⟨i,j⟩,rfl⟩ := coordinateIndex.surjective k
    fin_cases j <;> simp
  map_add' v w := by
    funext k
    by_cases h : (coordinateIndex.symm k).2 = 0 <;> simp [h]
  map_smul' a v := by
    funext k
    by_cases h : (coordinateIndex.symm k).2 = 0 <;> simp [h]

/-- The split basis with the two standard coordinate vectors at each of the
three labels in the orders used in the exterior multiplication. -/
def selectedCoordinateBasis : Basis (Fin 6) ℂ (Fin 3 → ℂ × ℂ) :=
  Basis.ofEquivFun selectedScalarCoordinates

theorem selectedCoordinateBasis_other_label (i k : Fin 3) (j : Fin 2) (hk : k ≠ i) :
    selectedCoordinateBasis (splitIndex i j) k = 0 := by
  have h : selectedCoordinateBasis (splitIndex i j) =
      selectedScalarCoordinates.symm (Pi.single (splitIndex i j) 1) := by
    apply selectedScalarCoordinates.injective
    change selectedCoordinateBasis.equivFun (selectedCoordinateBasis (splitIndex i j)) = _
    rw [LinearEquiv.apply_symm_apply]
    ext l
    by_cases hl : l = splitIndex i j
    · simp [hl]
    · simp [Ne.symm hl, hl]
  rw [h]
  change ((Pi.single (splitIndex i j) 1) (coordinateIndex (k,0)),
    (Pi.single (splitIndex i j) 1) (coordinateIndex (k,1))) = 0
  have hne (l : Fin 2) : splitIndex i j ≠ coordinateIndex (k,l) := by
    rw [coordinateIndex_apply]
    exact fun h => hk ((splitIndex_eq_iff.mp h).1.symm)
  simp [Pi.single_eq_of_ne (Ne.symm (hne 0)), Pi.single_eq_of_ne (Ne.symm (hne 1))]

/-- The selected exterior basis vectors are in the individual embedding
summands of the actual sixfold before taking their exterior product. -/
theorem actual_selected_basis_support (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (labels : Fin 3 → Emb E) (hlabels : Function.Injective labels)
    (i : Fin 3) (j : Fin 2) (σ : Emb E) (hσ : σ ≠ labels i) :
    realizationCoordinates E H B (insertSelectedH1 H B labels (selectedCoordinateBasis (splitIndex i j))) σ = 0 := by
  rw [← realizationCoordinateEquiv_apply]
  change (realizationCoordinateEquiv H B ((realizationCoordinateEquiv H B).symm
    (insertCoordinates labels (selectedCoordinateBasis _)))) σ = 0
  rw [LinearEquiv.apply_symm_apply]
  classical
  change (if σ ∈ Set.range labels then selectedCoordinateBasis (splitIndex i j) (Function.invFun labels σ) else 0) = 0
  by_cases hh : σ ∈ Set.range labels
  · obtain ⟨k,rfl⟩ := hh
    simp only [Set.mem_range_self, ↓reduceIte, Function.leftInverse_invFun hlabels k]
    exact selectedCoordinateBasis_other_label i k j (fun h => hσ (congrArg labels h))
  · simp only [hh, ↓reduceIte]

#print axioms selectH1_comp_insertSelectedH1
#print axioms linearIndependent_actual_selected_wedges
#print axioms actual_selected_basis_support

end

end Mumford.QuaternionHodgeStructure
