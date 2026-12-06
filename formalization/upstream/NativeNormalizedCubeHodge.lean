import MumfordUpstream.NativeMarkedCubeActiveLine
import MumfordUpstream.NativeCubicExteriorHodge
import MumfordUpstream.NativeFifthHodgeDisjoint
import MumfordUpstream.WeightOnePairedGenerators
import OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe

/-! # The actual Tate-twisted Hodge structure of the normalized cube -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open Mumford.AbelianProducts Mumford.AbelianPowerHodge Mumford.QuaternionTriple
open Mumford.HodgeCircle
open Mumford.PowerTensorCoordinates (factorwiseAction)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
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
private abbrev σK : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev labels (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) : Fin 3 → Emb E := fun i => (τ i).restrictScalars ℚ

private def binaryCoordinates (w : Word) : Fin 3 → ℂ × ℂ :=
  fun i => Basis.finTwoProd ℂ (w i)

private theorem binaryCoordinates_conjugate (w : Word) :
    (fun i => conjugateBinary (binaryCoordinates w i)) = binaryCoordinates w := by
  funext i
  unfold binaryCoordinates
  generalize w i = j
  fin_cases j <;> simp [Basis.finTwoProd_zero, Basis.finTwoProd_one, conjugateBinary]

private theorem projectedOrientedWords_conjugate
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (w : Word) :
    coefficientConjugation ((P m B R).variety.rationalCohomology 5) (projectedOrientedWord B R τ true w) =
      projectedOrientedWord B R τ false w := by
  have h := projectedPositiveWord_conjugate m B R τ (binaryCoordinates w)
  let A := (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
  change coefficientConjugation _ (A (nativeH1ProductClass ℂ 4 (S m B R)
    (orientedMarkedAuxiliarySlots m B (labels τ) ε R σK true (binaryCoordinates w)))) =
    A (nativeH1ProductClass ℂ 4 (S m B R) (orientedMarkedAuxiliarySlots m B
      (fun j => conjugateEmbedding (labels τ j)) ε R σK false
      (fun j => conjugateBinary (binaryCoordinates w j)))) at h
  rw [binaryCoordinates_conjugate] at h
  refine (congrArg (coefficientConjugation _) (projectedWord_eq_oriented_vectors m B R τ true w)).trans ?_
  exact h.trans (projectedWord_eq_oriented_vectors m B R τ false w).symm

/-- The entire projected normalized cube, with its geometric
bidegrees shifted by two, carries a weight-one Hodge structure. The
rational exterior comparison on it preserves that structure. -/
theorem native_normalized_cube_weightOne_comparison {T : AbelianVariety}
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
    (D : Module.End ℚ ((P m B R).variety.rationalCohomology 5))
    (hspan : ((nativeWordImage 4 (S m B R) D).subtype.baseChange ℂ).range =
      Submodule.span ℂ (Set.range fun ow : Bool × Word => projectedOrientedWord B R τ ow.1 ow.2)) :
    let U := nativeWordImage 4 (S m B R) D
    let j := (bettiComplexificationEquiv (P m B R).variety 5).toLinearMap.comp (U.subtype.baseChange ℂ)
    ∃ H : WeightOneHodgeStructure U,
      H.holomorphic = ((P m B R).variety.pureBettiSubspace 3 2).comap j ∧
      H.antiholomorphic = ((P m B R).variety.pureBettiSubspace 2 3).comap j ∧
      IsHodgeMap H J (f.comp U.subtype) := by
  classical
  let V := (P m B R).variety.rationalCohomology 5
  let U := nativeWordImage 4 (S m B R) D
  letI hV : FiniteDimensional ℚ V := OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness.integralProjective_cohomology_finite
    (P m B R).variety 5
  let U₀ : Submodule ℚ V := U
  letI : FiniteDimensional ℚ U := @FiniteDimensional.finiteDimensional_submodule ℚ V _ _ _ hV U₀
  let : Module.Free ℚ ℂ := Module.Free.of_basis (Basis.ofVectorSpace ℚ ℂ)
  let : Module.Flat ℚ ℂ := Module.Flat.of_free
  let i := U.subtype.baseChange ℂ
  have hi : Function.Injective i := Module.Flat.lTensor_preserves_injective_linearMap U.subtype Subtype.val_injective
  let ec := LinearEquiv.ofInjective i hi
  let j := (bettiComplexificationEquiv (P m B R).variety 5).toLinearMap.comp i
  let W (w : Word) := nativeProjectedActiveWord m B R (labels τ) σK true (binaryCoordinates w) active
  have hmem (w : Word) (x : ℂ × ℂ) : W w x ∈ i.range := by
    rw [show i.range = _ from hspan]
    exact nativeProjectedActiveWord_mem_span m B R τ true w active x
  let p (w : Word) := ec.symm.toLinearMap.comp ((W w).codRestrict i.range (hmem w))
  have hp (w : Word) (x : ℂ × ℂ) : i (p w x) = W w x :=
    congrArg Subtype.val (ec.apply_symm_apply ⟨W w x,hmem w x⟩)
  have hconj (u : Complexification U) :
      i (coefficientConjugation U u) = coefficientConjugation V (i u) :=
    baseChange_coefficientConjugation U.subtype u
  have hplusWords (w : Word) : i (p w (binaryCoordinates w active)) = projectedOrientedWord B R τ true w := by
    rw [hp]
    have hw : Function.update w active (w active) = w := by
      funext k
      by_cases hk : k = active
      · subst k
        simp
      · simp [Function.update_of_ne hk]
    exact (nativeProjectedActiveWord_basis m B R τ true w active (w active)).trans
      (congrArg (projectedOrientedWord B R τ true) hw)
  have hminusWords (w : Word) :
      i (coefficientConjugation U (p w (binaryCoordinates w active))) = projectedOrientedWord B R τ false w := by
    exact (hconj _).trans ((congrArg (coefficientConjugation V) (hplusWords w)).trans
      (projectedOrientedWords_conjugate m B R τ w))
  let L₀ : Set (Complexification U) := {u | ∃ w x, p w x = u}
  let G := L₀ ∪ (coefficientConjugation U '' L₀)
  have hgen : Submodule.span ℂ G = ⊤ := by
    apply top_unique
    intro u _
    let Q := (Submodule.span ℂ G).map i
    have hQ : i.range ≤ Q := by
      rw [show i.range = _ from hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨o,w⟩,rfl⟩
      cases o
      · exact ⟨_,Submodule.subset_span (Or.inr ⟨_,⟨w,_,rfl⟩,rfl⟩),hminusWords w⟩
      · exact ⟨_,Submodule.subset_span (Or.inl ⟨w,_,rfl⟩),hplusWords w⟩
    obtain ⟨u',hu',he⟩ := hQ (Set.mem_range_self u)
    exact hi he ▸ hu'
  let fU := f.comp U.subtype
  let H₁ := m.holomorphicAt (labels τ active)
  let H₂ := m.antiholomorphicAt (labels τ active)
  have hCompl : IsCompl H₁ H₂ := m.complementary _
  have hPair (w : Word) (x : ℂ × ℂ) (s : Bool) (hx : x ∈ if s then H₁ else H₂) :
      (if s then j (p w x) ∈ (P m B R).variety.pureBettiSubspace 3 2
       else j (p w x) ∈ (P m B R).variety.pureBettiSubspace 2 3) ∧
      (if s then j (coefficientConjugation U (p w x)) ∈ (P m B R).variety.pureBettiSubspace 2 3
       else j (coefficientConjugation U (p w x)) ∈ (P m B R).variety.pureBettiSubspace 3 2) ∧
      (fU.baseChange ℂ (p w x) ∈ if s then J.holomorphic else J.antiholomorphic) ∧
      (fU.baseChange ℂ (coefficientConjugation U (p w x)) ∈ if s then J.antiholomorphic else J.holomorphic) := by
    let y := Function.update (binaryCoordinates w) active x
    have hy : y active ∈ if s then m.holomorphicAt (labels τ active) else m.antiholomorphicAt (labels τ active) := by
      simpa [y,H₁,H₂] using hx
    obtain ⟨hS,hT⟩ := exteriorComparison_matches_positive_hodge_type m B R J d a τ b n f hf
      active M hW hm hε horient hplus hminus y s hy
    obtain ⟨hC,hTC⟩ := exteriorComparison_matches_opposite_hodge_type m B R J f τ active hm hε horient y s hy hT
    let A := (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
    let y₁ := A (nativeH1ProductClass ℂ 4 (S m B R) (orientedMarkedAuxiliarySlots m B (labels τ) ε R σK true y))
    let y₂ := A (nativeH1ProductClass ℂ 4 (S m B R) (orientedMarkedAuxiliarySlots m B
      (fun j => conjugateEmbedding (labels τ j)) ε R σK false (fun i => conjugateBinary (y i))))
    have hy₁ : i (p w x) = y₁ := (hp w x).trans (nativeProjectedActiveWord_apply m B R
      (labels τ) σK true (binaryCoordinates w) active x)
    have hy₂ : i (coefficientConjugation U (p w x)) = y₂ := (hconj _).trans
      ((congrArg (coefficientConjugation V) hy₁).trans (projectedPositiveWord_conjugate m B R τ y))
    have hj₁ : j (p w x) = bettiComplexificationEquiv (P m B R).variety 5 y₁ :=
      congrArg (bettiComplexificationEquiv (P m B R).variety 5) hy₁
    have hj₂ : j (coefficientConjugation U (p w x)) = bettiComplexificationEquiv (P m B R).variety 5 y₂ :=
      congrArg (bettiComplexificationEquiv (P m B R).variety 5) hy₂
    refine ⟨?_,?_,?_,?_⟩
    · rw [hj₁]
      exact hS
    · rw [hj₂]
      exact hC
    · change (f.comp U.subtype).baseChange ℂ (p w x) ∈ _
      rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
      exact (congrArg (f.baseChange ℂ) hy₁).symm ▸ hT
    · change (f.comp U.subtype).baseChange ℂ (coefficientConjugation U (p w x)) ∈ _
      rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
      exact (congrArg (f.baseChange ℂ) hy₂).symm ▸ hTC
  exact weightOneHodge_of_active_line_family j
    ((bettiComplexificationEquiv (P m B R).variety 5).injective.comp hi)
    ((P m B R).variety.pureBettiSubspace 3 2) ((P m B R).variety.pureBettiSubspace 2 3)
    (abelian_fifth_hodge_types_disjoint (P m B R)) p H₁ H₂ hCompl hgen
    (fun w x hx => ⟨(hPair w x true hx).1,(hPair w x true hx).2.1⟩)
    (fun w x hx => ⟨(hPair w x false hx).1,(hPair w x false hx).2.1⟩)
    J fU (fun w x hx => (hPair w x true hx).2.2.1) (fun w x hx => (hPair w x false hx).2.2.2)

#print axioms native_normalized_cube_weightOne_comparison

end

end Mumford.QuaternionHodgeStructure
