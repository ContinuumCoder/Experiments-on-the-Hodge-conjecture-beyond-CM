import MumfordUpstream.NativeCubicExteriorAlternation
import MumfordUpstream.NativeCubicWordHodgeLine
import MumfordUpstream.NativeAuxiliaryWordConjugation

/-! # The normalized exterior comparison on actual Hodge lines -/

namespace Mumford.QuaternionHodgeStructure

open CategoryTheory Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open CohomologyBaseChange.CM ScalarDescent.CM
open Mumford.AbelianProducts Mumford.QuaternionSector Mumford.QuaternionTriple
open Mumford.AbelianPowerHodge Mumford.HodgeCircle
open Mumford.PowerTensorCoordinates (factorwiseAction)
open Mumford.ExteriorSquare (geometricCupComparison)
open Mumford.Betti (pullback)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

private abbrev markedHodge (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

variable (m : MarkedPeriod E) (B : CMKnownResults.CM.HodgeRealization (markedHodge m))
  {ε : TypeHodgeStructure.CMEmbeddingType K} (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)

private abbrev P := auxiliaryProduct B.abelianVariety R.abelianVariety
private abbrev S := auxiliaryFactor B.abelianVariety R.abelianVariety
private abbrev slot (j : Fin 5) := Complexification ((S m B R j).variety.rationalCohomology 1)
private abbrev labels (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) : Fin 3 → Emb E := fun i => (τ i).restrictScalars ℚ
private abbrev σK : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ

private abbrev positiveWord (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (x : Fin 3 → ℂ × ℂ) :=
  nativeH1ProductClass ℂ 4 (S m B R) (orientedMarkedAuxiliarySlots m B (labels τ) ε R σK true x)

private theorem finite_pullback_average_mem_pure
    {X : Mumford.Betti.Variety} {ι : Type*} [Fintype ι]
    (φ : ι → (X.toOver ⟶ X.toOver)) (a : ι → ℚ) (p q : ℕ)
    (x : Complexification (X.rationalCohomology (p + q)))
    (hx : singularCohomologyComplexification (Betti.Scheme.schemePointSpace X.toOver) (p + q) x ∈
      X.pureBettiSubspace p q) :
    singularCohomologyComplexification (Betti.Scheme.schemePointSpace X.toOver) (p + q)
      ((∑ i, a i • pullback (φ i) (p + q) : Module.End ℚ (X.rationalCohomology (p + q))).baseChange ℂ x) ∈
      X.pureBettiSubspace p q := by
  classical
  let V := X.rationalCohomology (p + q)
  let ev : (Complexification V →ₗ[ℂ] Complexification V) →ₗ[ℚ] Complexification V := {
    toFun f := f x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let E := singularCohomologyComplexification (Betti.Scheme.schemePointSpace X.toOver) (p + q)
  let U := (X.pureBettiSubspace p q).comap E
  let T := ev.comp (LinearMap.baseChangeHom ℚ ℂ V V)
  change T (∑ i, a i • pullback (φ i) (p + q)) ∈ U.restrictScalars ℚ
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  exact Albanese.HodgeComparisonIs.CM.Construction.pullback_mem_geometricHodgePiece (φ i) p q x hx

/-- In the marked orientation, the determinant comparison carries
the active line to the corresponding canonical Hodge line of the fourfold.
The statement includes the actual geometric antisymmetrization. -/
theorem exteriorComparison_positive_line {T : AbelianVariety}
    (J : WeightOneHodgeStructure (T.variety.rationalCohomology 1))
    (d : Basis Word ℂ (Complexification (T.variety.rationalCohomology 1)))
    (a : Basis (Fin 3) K E) (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (b : Fin 3 → ℂ) (n : ℂ)
    (f : (P m B R).variety.rationalCohomology 5 →ₗ[ℚ] T.variety.rationalCohomology 1)
    (hf : ∀ v : ∀ j, slot m B R j, d.equivFun ((f.baseChange ℂ)
      (nativeH1ProductClass ℂ 4 (S m B R) v)) = exteriorComparisonCoordinates B R a τ b n v)
    (active : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hW : weightOneAction J (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis d) (oneFactorMatrix active M))
    (x : Fin 3 → ℂ × ℂ) (s : Bool)
    (hx : M.mulVec ![(x active).1, (x active).2] =
      (if s then Complex.I else -Complex.I) • ![(x active).1, (x active).2]) :
    f.baseChange ℂ ((nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
      (positiveWord m B R τ x)) ∈ if s then J.holomorphic else J.antiholomorphic := by
  let v : ∀ j, slot m B R j := orientedMarkedAuxiliarySlots m B (labels τ) ε R σK true x
  let coordinates (i : Fin 3) : Fin 2 → ℂ := ![(x i).1, (x i).2]
  let scale := (orientationMatrix a τ).det⁻¹
  have hAverage := exteriorComparison_nativeCubeAverage B R d a τ b n f hf v
  have hCoordinates := (hf v).trans (exteriorComparisonCoordinates_marked_vectors R m B a τ b n x)
  have he : f.baseChange ℂ (positiveWord m B R τ x) =
      scale • nativeDecomposableWord d coordinates := by
    apply d.equivFun.injective
    change d.equivFun (f.baseChange ℂ (nativeH1ProductClass ℂ 4 (S m B R) v)) = _
    rw [hCoordinates, map_smul, nativeDecomposableWord, LinearEquiv.apply_symm_apply]
  have hType := nativeDecomposableWord_mem_type (U := T.variety.rationalCohomology 1)
    J d active M hW coordinates s hx scale
  exact (hAverage.trans he).symm ▸ hType

/-- The positive marked word and its image lie in the two geometric
Hodge types that match after the twist by two. -/
theorem exteriorComparison_matches_positive_hodge_type {T : AbelianVariety}
    (J : WeightOneHodgeStructure (T.variety.rationalCohomology 1))
    (d : Basis Word ℂ (Complexification (T.variety.rationalCohomology 1)))
    (a : Basis (Fin 3) K E) (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (b : Fin 3 → ℂ) (n : ℂ)
    (f : (P m B R).variety.rationalCohomology 5 →ₗ[ℚ] T.variety.rationalCohomology 1)
    (hf : ∀ v : ∀ j, slot m B R j, d.equivFun ((f.baseChange ℂ)
      (nativeH1ProductClass ℂ 4 (S m B R) v)) = exteriorComparisonCoordinates B R a τ b n v)
    (active : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hW : weightOneAction J (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis d) (oneFactorMatrix active M))
    (hm : m.active = labels τ active) (hε : ε.val σK = true)
    (horient : ∀ i, m.orient (labels τ i) = true)
    (hplus : ∀ x ∈ m.holomorphicAt m.active, M.mulVec ![x.1, x.2] = Complex.I • ![x.1, x.2])
    (hminus : ∀ x ∈ m.antiholomorphicAt m.active, M.mulVec ![x.1, x.2] = -Complex.I • ![x.1, x.2])
    (x : Fin 3 → ℂ × ℂ) (s : Bool)
    (hx : x active ∈ if s then m.holomorphicAt (labels τ active)
      else m.antiholomorphicAt (labels τ active)) :
    (let y := singularCohomologyComplexification (Betti.Scheme.schemePointSpace (P m B R).toOver) 5
      ((nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ (positiveWord m B R τ x))
     if s then y ∈ (P m B R).variety.pureBettiSubspace 3 2
     else y ∈ (P m B R).variety.pureBettiSubspace 2 3) ∧
    (f.baseChange ℂ ((nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
      (positiveWord m B R τ x)) ∈ if s then J.holomorphic else J.antiholomorphic) := by
  have hc (i : Fin 3) (hi : i ≠ active) : labels τ i ≠ m.active := by
    rw [hm]
    intro h
    apply hi
    apply τ.injective
    ext x
    exact DFunLike.congr_fun h x
  let J₀ := Albanese.HodgeComparisonIs.CM.Construction.canonicalH1 (P m B R).variety
  let C := geometricCupComparison (P m B R) J₀ rfl rfl
  have hs := orientedMarkedAuxiliaryWord_mem_pure_at m B (labels τ) ε R σK hε C rfl rfl
    active true s x horient (fun i hi => hc i hi) hx
  constructor
  · cases s
    · exact finite_pullback_average_mem_pure
        (nativeCubePermutationMap B.abelianVariety R.abelianVariety) (fun _ => 1 / 6) 2 3 _ hs
    · exact finite_pullback_average_mem_pure
        (nativeCubePermutationMap B.abelianVariety R.abelianVariety) (fun _ => 1 / 6) 3 2 _ hs
  · apply exteriorComparison_positive_line m B R J d a τ b n f hf active M hW x s
    rw [← hm] at hx
    cases s
    · exact hminus _ hx
    · exact hplus _ hx

#print axioms exteriorComparison_positive_line
#print axioms exteriorComparison_matches_positive_hodge_type

private abbrev conj : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ

private theorem scalarConjugate_eq_coefficientConjugation
    {V : Type*} [AddCommGroup V] [Module ℚ V] (x : Complexification V) :
    scalarConjugate ℚ ℂ V conj x = coefficientConjugation V x := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem markedSixfoldVector_conjugate (σ : Emb E) (x : ℂ × ℂ) :
    scalarConjugate ℚ ℂ _ conj (markedSixfoldVector m B σ x) =
      markedSixfoldVector m B (conjugateEmbedding σ) (conjugateBinary x) := by
  classical
  let e := realizationCoordinateEquiv (markedHodge m) B
  have hbase (v : Complexification (B.abelianVariety.variety.rationalCohomology 1)) :
      (B.comparison.symm.baseChange ℚ ℂ _ _) (scalarConjugate ℚ ℂ _ conj v) =
        coefficientConjugation _ ((B.comparison.symm.baseChange ℚ ℂ _ _) v) := by
    induction v using TensorProduct.inductionOn with
    | tmul a x => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hc (v : Complexification (B.abelianVariety.variety.rationalCohomology 1)) (τ : Emb E) :
      e (scalarConjugate ℚ ℂ _ conj v) τ = conjugateBinary (e v (conjugateEmbedding τ)) := by
    simp only [e, realizationCoordinateEquiv, LinearEquiv.trans_apply, hbase, coordinates_conjugation]
  apply e.injective
  funext τ
  rw [hc]
  change conjugateBinary (e (e.symm (Pi.single σ x)) (conjugateEmbedding τ)) =
    e (e.symm (Pi.single (conjugateEmbedding σ) (conjugateBinary x))) τ
  simp only [LinearEquiv.apply_symm_apply, Pi.single_apply]
  by_cases h : τ = conjugateEmbedding σ
  · subst τ
    simp only [conjugateEmbedding_involutive, ite_true]
  · have hs : conjugateEmbedding τ ≠ σ := by
      intro hs
      apply h
      simpa only [conjugateEmbedding_involutive] using congrArg conjugateEmbedding hs
    simp [hs, h, conjugateBinary]

private abbrev negativeWord (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (x : Fin 3 → ℂ × ℂ) :=
  nativeH1ProductClass ℂ 4 (S m B R)
    (orientedMarkedAuxiliarySlots m B (fun i => conjugateEmbedding (labels τ i)) ε R σK false
      (fun i => conjugateBinary (x i)))

private theorem positiveWord_conjugate (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (x : Fin 3 → ℂ × ℂ) :
    coefficientConjugation ((P m B R).variety.rationalCohomology 5) (positiveWord m B R τ x) =
      negativeWord m B R τ x := by
  rw [← scalarConjugate_eq_coefficientConjugation]
  refine (nativeH1ProductClass_conjugate conj 4 (S m B R)
    (orientedMarkedAuxiliarySlots m B (labels τ) ε R σK true x)).trans ?_
  congr 1
  funext j
  fin_cases j
  · exact markedSixfoldVector_conjugate m B (labels τ 0) (x 0)
  · exact markedSixfoldVector_conjugate m B (labels τ 1) (x 1)
  · exact markedSixfoldVector_conjugate m B (labels τ 2) (x 2)
  · exact markedEllipticEigenvector_conjugate_zero ε R σK
  · exact markedEllipticEigenvector_conjugate_zero ε R σK

/-- Coefficient conjugation commutes with the rational cube projector
and exchanges the two actual oriented words. -/
theorem projectedPositiveWord_conjugate (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (x : Fin 3 → ℂ × ℂ) :
    coefficientConjugation ((P m B R).variety.rationalCohomology 5)
      ((nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ (positiveWord m B R τ x)) =
      (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ (negativeWord m B R τ x) := by
  let a := nativeCubeAverage B.abelianVariety R.abelianVariety
  exact (baseChange_coefficientConjugation a (positiveWord m B R τ x)).symm.trans
    (congrArg (a.baseChange ℂ) (positiveWord_conjugate m B R τ x))

/-- The conjugate marked sector has the opposite pair of geometric Hodge
types, with the same rational comparison and the same cube projector. -/
theorem exteriorComparison_matches_opposite_hodge_type {T : AbelianVariety}
    (J : WeightOneHodgeStructure (T.variety.rationalCohomology 1))
    (f : (P m B R).variety.rationalCohomology 5 →ₗ[ℚ] T.variety.rationalCohomology 1)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (active : Fin 3) (hm : m.active = labels τ active)
    (hε : ε.val σK = true) (horient : ∀ i, m.orient (labels τ i) = true)
    (x : Fin 3 → ℂ × ℂ) (s : Bool)
    (hx : x active ∈ if s then m.holomorphicAt (labels τ active)
      else m.antiholomorphicAt (labels τ active))
    (hImage : f.baseChange ℂ ((nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
      (positiveWord m B R τ x)) ∈ if s then J.holomorphic else J.antiholomorphic) :
    (let y := singularCohomologyComplexification (Betti.Scheme.schemePointSpace (P m B R).toOver) 5
      ((nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ (negativeWord m B R τ x))
     if s then y ∈ (P m B R).variety.pureBettiSubspace 2 3
     else y ∈ (P m B R).variety.pureBettiSubspace 3 2) ∧
    (f.baseChange ℂ ((nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
      (negativeWord m B R τ x)) ∈ if s then J.antiholomorphic else J.holomorphic) := by
  have hc (i : Fin 3) (hi : i ≠ active) : conjugateEmbedding (labels τ i) ≠ conjugateEmbedding m.active := by
    rw [hm]
    intro h
    apply hi
    apply τ.injective
    have he := congrArg conjugateEmbedding h
    simp only [conjugateEmbedding_involutive] at he
    ext x
    exact DFunLike.congr_fun he x
  have ho (i : Fin 3) : m.orient (conjugateEmbedding (labels τ i)) = false := by
    simp [m.orient_conjugate, horient i]
  have hType : conjugateBinary (x active) ∈ if !s then
      m.holomorphicAt (conjugateEmbedding (labels τ active))
      else m.antiholomorphicAt (conjugateEmbedding (labels τ active)) := by
    cases s
    · exact (m.conjugate_mem (labels τ active) (conjugateBinary (x active))).mp
        (by simpa [conjugateBinary] using hx)
    · exact (m.conjugate_mem (conjugateEmbedding (labels τ active)) (x active)).mpr
        (by simpa only [conjugateEmbedding_involutive, ite_true] using hx)
  let J₀ := Albanese.HodgeComparisonIs.CM.Construction.canonicalH1 (P m B R).variety
  let C := geometricCupComparison (P m B R) J₀ rfl rfl
  have hs := orientedMarkedAuxiliaryWord_mem_pure_at m B (fun i => conjugateEmbedding (labels τ i))
    ε R σK hε C rfl rfl active false (!s) (fun i => conjugateBinary (x i)) ho hc hType
  constructor
  · cases s
    · exact finite_pullback_average_mem_pure
        (nativeCubePermutationMap B.abelianVariety R.abelianVariety) (fun _ => 1 / 6) 3 2 _ hs
    · exact finite_pullback_average_mem_pure
        (nativeCubePermutationMap B.abelianVariety R.abelianVariety) (fun _ => 1 / 6) 2 3 _ hs
  · let a := nativeCubeAverage B.abelianVariety R.abelianVariety
    suffices ht : (f.comp a).baseChange ℂ (negativeWord m B R τ x) ∈
        (if s then J.antiholomorphic else J.holomorphic) by
      rw [LinearMap.baseChange_comp, LinearMap.comp_apply] at ht
      exact ht
    rw [← positiveWord_conjugate m B R τ x, baseChange_coefficientConjugation,
      LinearMap.baseChange_comp, LinearMap.comp_apply]
    cases s
    · apply (J.conjugate_mem _).mp
      simpa only [coefficientConjugation_involutive, Bool.false_eq_true, if_false, a] using hImage
    · exact (J.conjugate_mem _).mpr hImage

#print axioms exteriorComparison_matches_opposite_hodge_type

end

end Mumford.QuaternionHodgeStructure
