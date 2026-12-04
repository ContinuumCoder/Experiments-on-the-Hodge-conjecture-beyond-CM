import MumfordUpstream.AuxiliaryCurveProductPullback
import MumfordUpstream.NormalizedCurvePairingCertificate
import MumfordUpstream.QuaternionCurveEigenpairing
import MumfordUpstream.EllipticCurveEigenpairing
import MumfordUpstream.NativeCubePermutationAverage

/-! The middle cup pairing of the sixteen projected marked words. -/

namespace Mumford.QuaternionHodgeStructure

open CategoryTheory CategoryTheory.Limits Module
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM Mumford.Betti
open Mumford.AbelianProducts Mumford.QuaternionTriple
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000
set_option maxRecDepth 4096

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

private abbrev H (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

variable {ε : TypeHodgeStructure.CMEmbeddingType K}
  (m : MarkedPeriod E) (B : CMKnownResults.CM.HodgeRealization (H m))
  (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
  (C : Fin 5 → Variety)
  (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
  (τ : Fin 3 ≃ (E →ₐ[K] ℂ))

private abbrev σK : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ

private abbrev slotPair (hC : ∀ i, (C i).complexDimension = 1) (j : Fin 5) :=
  LinearMap.BilinForm.baseChange ℂ (pairingLinear (C j) 1 1 (by rw [hC j]))

private abbrev middlePair (hC : ∀ i, (C i).complexDimension = 1) :=
  LinearMap.BilinForm.baseChange ℂ (pairingLinear (productOfCurves C) 5 5
    (by rw [productOfCurves_complexDimension C hC]))

private def pullSlot (labels : Fin 3 → Emb E) (j : Fin 5) (l : Fin 2) :
    Complexification ((C j).rationalCohomology 1) :=
  (pullback (g j) 1).baseChange ℂ (markedAuxiliarySlotFamily (H m) B labels ε R σK j l)

private def traceEntry (o : Bool) (j : Fin 3) (l : Fin 2) : ℂ :=
  let σ := orientedEmbedding τ (o,j)
  if l = 0 then σ m.ξ else σ m.η

private def indices (o : Bool) (_ : Fin 2) : Fin 2 := if o then 0 else 1

/-- Factor classes of a term in the normalized alternating sum. -/
def signedWordFactors (o : Bool) (w : Word) (π : Equiv.Perm (Fin 3)) (j : Fin 5) :
    Complexification ((C j).rationalCohomology 1) :=
  pullSlot m B R C g (fun i => orientedEmbedding τ (o,π.symm i)) j
    (Fin.append (w ∘ π.symm) (indices o) j)

/-- The sixteen projected words on the actual product of the curves. -/
def pulledProjectedWord (i : Bool × Word) :
    Complexification ((productOfCurves C).rationalCohomology 5) :=
  (pullback (auxiliaryComparison C (curveFactorProjection C) B.abelianVariety R.abelianVariety g) 5).baseChange ℂ
    (projectedOrientedWord B R τ i.1 i.2)

private theorem pulledProjectedWord_eq_avg (i : Bool × Word) :
    pulledProjectedWord m B R C g τ i =
      (6 : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin 3), ((π.sign : ℤ) : ℂ) •
        coefficientCurveProductMiddleClass ℂ C (signedWordFactors m B R C g τ i.1 i.2 π) := by
  classical
  unfold pulledProjectedWord projectedOrientedWord
  rw [nativeCubeAverage_word_eq_signed_sum,map_smul,map_sum]
  apply congrArg ((6 : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro π _
  rw [map_smul,auxiliaryComparison_pullback_curveProductWord]
  apply congrArg (((π.sign : ℤ) : ℂ) • ·)
  apply congrArg (coefficientCurveProductMiddleClass ℂ C)
  have h := permutedExteriorCubeSlots_marked B R π (fun j => orientedEmbedding τ (i.1,j))
    σK i.2 (indices i.1)
  change permutedExteriorCubeSlots B R π (markedOrientedSlots B R τ i.1 i.2) = _ at h
  change (fun j => (pullback (g j) 1).baseChange ℂ
    (permutedExteriorCubeSlots B R π (markedOrientedSlots B R τ i.1 i.2) j)) = _
  rw [h]
  rfl

/-- The product action on a projected word has a common character
when the ordered summands all have that character. -/
theorem pulledProjectedWord_scalar_under_curveProductMap
    (f : ∀ j, (C j).toOver ⟶ (C j).toOver) (i : Bool × Word)
    (c : Equiv.Perm (Fin 3) → Fin 5 → ℂ) (b : ℂ)
    (hActions : ∀ π j, (pullback (f j) 1).baseChange ℂ
      (signedWordFactors m B R C g τ i.1 i.2 π j) =
        c π j • signedWordFactors m B R C g τ i.1 i.2 π j)
    (hCharacter : ∀ π, (∏ j, c π j) = b) :
    (pullback (curveProductMap C C f) 5).baseChange ℂ (pulledProjectedWord m B R C g τ i) =
      b • pulledProjectedWord m B R C g τ i := by
  classical
  simp only [pulledProjectedWord_eq_avg, map_smul, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [curveProductMap_pullback_middleClass]
  simp only [hActions]
  rw [coefficientCurveProductMiddleClass_smul, hCharacter]
  simp only [smul_smul]
  congr 1
  ring

theorem pulledProjectedWord_invariant_under_curveProductMap
    (f : ∀ j, (C j).toOver ⟶ (C j).toOver) (i : Bool × Word)
    (c : Equiv.Perm (Fin 3) → Fin 5 → ℂ)
    (hActions : ∀ π j, (pullback (f j) 1).baseChange ℂ
      (signedWordFactors m B R C g τ i.1 i.2 π j) =
        c π j • signedWordFactors m B R C g τ i.1 i.2 π j)
    (hCharacter : ∀ π, (∏ j, c π j) = 1) :
    (pullback (curveProductMap C C f) 5).baseChange ℂ (pulledProjectedWord m B R C g τ i) =
      pulledProjectedWord m B R C g τ i := by
  simpa only [one_smul] using
    pulledProjectedWord_scalar_under_curveProductMap m B R C g τ f i c 1 hActions hCharacter

#print axioms pulledProjectedWord_invariant_under_curveProductMap

/-- The middle word on the actual source product is invariant under a
block permutation as soon as the factor comparisons commute with it. -/
theorem pulledProjectedWord_invariant_under_curvePermutation (π : Equiv.Perm (Fin 3))
    (hC : ∀ j, C (auxiliaryCubePermutation π j) = C j)
    (hg : ∀ j, eqToHom (congrArg (fun X : Variety => X.toOver) (hC j)) ≫ g j =
      g (auxiliaryCubePermutation π j) ≫ eqToHom (congrArg
        (fun A : CMAbelianVariety.CM.AbelianVariety => A.toOver)
        (auxiliaryCubePermutation_preserves_factor B.abelianVariety R.abelianVariety π j)))
    (i : Bool × Word) :
    (pullback (curveProductPermutation C (auxiliaryCubePermutation π) hC) 5).baseChange ℂ
        (pulledProjectedWord m B R C g τ i) =
      pulledProjectedWord m B R C g τ i := by
  let A := auxiliaryFactor B.abelianVariety R.abelianVariety
  let v := auxiliaryComparison C (curveFactorProjection C) B.abelianVariety R.abelianVariety g
  let c := curveProductPermutation C (auxiliaryCubePermutation π) hC
  let a := nativeCubePermutationMap B.abelianVariety R.abelianVariety π
  have ha (k : Fin 5) : a ≫ factorProjection 4 A k =
      factorProjection 4 A (auxiliaryCubePermutation π k) ≫ eqToHom (congrArg
        (fun X : CMAbelianVariety.CM.AbelianVariety => X.toOver)
        (auxiliaryCubePermutation_preserves_factor B.abelianVariety R.abelianVariety π k)) :=
    factorPermutationMap_proj 4 A (auxiliaryCubePermutation π)
      (auxiliaryCubePermutation_preserves_factor B.abelianVariety R.abelianVariety π) k
  have hv (k : Fin 5) : v ≫ factorProjection 4 A k = curveFactorProjection C k ≫ g k :=
    auxiliaryComparison_proj C (curveFactorProjection C) B.abelianVariety R.abelianVariety g k
  have hCommuting : c ≫ v = v ≫ a := by
    apply (finiteProductIsLimit 4 A).hom_ext
    intro j
    let k := j.as
    change (c ≫ v) ≫ factorProjection 4 A k = (v ≫ a) ≫ factorProjection 4 A k
    rw [Category.assoc, hv, ← Category.assoc, curveProductPermutation_projection,
      Category.assoc, hg k, Category.assoc, ha, ← Category.assoc v, hv]
    simp only [Category.assoc]
  have hNat : (pullback c 5).comp (pullback v 5) = (pullback v 5).comp (pullback a 5) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, pullback_comp_eval]
    rw [hCommuting]
  have hNatℂ := congrArg (LinearMap.baseChange ℂ) hNat
  have hFixed := congrArg (LinearMap.baseChange ℂ)
    (permutation_comp_nativeCubeAverage B.abelianVariety R.abelianVariety π)
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hNatℂ
  rw [LinearMap.baseChange_comp] at hFixed
  unfold pulledProjectedWord
  change ((pullback c 5).baseChange ℂ ∘ₗ (pullback v 5).baseChange ℂ)
      (projectedOrientedWord B R τ i.1 i.2) = _
  rw [hNatℂ]
  unfold projectedOrientedWord
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply ((pullback a 5).baseChange ℂ), hFixed]

#print axioms pulledProjectedWord_invariant_under_curvePermutation

private theorem each_permuted_coordinate_eq_iff (i j : Bool × Word) (π ρ : Equiv.Perm (Fin 3)) :
    (∀ k, i.1 = j.1 ∧ π.symm k = ρ.symm k ∧ i.2 (π.symm k) = j.2 (ρ.symm k)) ↔
      i = j ∧ π = ρ := by
  constructor
  · intro h
    have hp : π.symm = ρ.symm := Equiv.ext fun k => (h k).2.1
    have he : π = ρ := by simpa using congrArg Equiv.symm hp
    subst ρ
    have hw : i.2 = j.2 := funext fun k => by simpa using (h (π k)).2.2
    exact ⟨Prod.ext (h 0).1 hw,rfl⟩
  · rintro ⟨rfl,rfl⟩ k
    exact ⟨rfl,rfl,rfl⟩

private theorem permutedWordProduct (v : Bool → Fin 3 → Fin 2 → ℂ)
    (c : Fin 3 → ℂ) (e : Fin 2 → Bool → ℂ)
    (i j : Bool × Word) (π ρ : Equiv.Perm (Fin 3)) :
    (∏ k : Fin 3, if i.1 = j.1 ∧ π.symm k = ρ.symm k ∧ i.2 (π.symm k) = j.2 (ρ.symm k) then
      c k * v j.1 (ρ.symm k) (j.2 (ρ.symm k)) else 0) *
        (∏ k : Fin 2, if i.1 = j.1 then e k j.1 else 0) =
      if i = j ∧ π = ρ then
        ((∏ k, c k) * ∏ k : Fin 3, v i.1 k (i.2 k)) * ∏ k : Fin 2, e k i.1
      else 0 := by
  classical
  by_cases h : i = j ∧ π = ρ
  · rcases h with ⟨rfl,rfl⟩
    simp only [if_true, and_self]
    rw [Finset.prod_mul_distrib, Equiv.prod_comp π.symm (fun k : Fin 3 => v i.1 k (i.2 k))]
  · have hx : ¬ ∀ k, i.1 = j.1 ∧ π.symm k = ρ.symm k ∧ i.2 (π.symm k) = j.2 (ρ.symm k) :=
      fun H => h ((each_permuted_coordinate_eq_iff i j π ρ).mp H)
    obtain ⟨k,hk⟩ := not_forall.mp hx
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk),zero_mul]

/-- The compact middle pairing tests each projected word against the same
indices at the conjugate orientation. The five component formulas are
the three binary trace pairings and the two elliptic pairings. -/
theorem exists_pulledProjectedWord_dual_pairing
    (hC : ∀ i, (C i).complexDimension = 1)
    (c : Fin 3 → ℂ) (hc : ∀ j, c j ≠ 0)
    (e : Fin 2 → Bool → ℂ) (he : ∀ j o, e j o ≠ 0)
    (hThree : ∀ (j : Fin 3) (o r : Bool) (u v : Fin 3) (k l : Fin 2),
      slotPair C hC (j.castAdd 2)
        (pullSlot m B R C g (fun _ => orientedEmbedding τ (!o,u)) (j.castAdd 2) k)
        (pullSlot m B R C g (fun _ => orientedEmbedding τ (r,v)) (j.castAdd 2) l) =
      if o = r ∧ u = v ∧ k = l then c j * traceEntry m τ r v l else 0)
    (hTwo : ∀ (j : Fin 2) (o r : Bool),
      slotPair C hC (j.natAdd 3)
        (pullSlot m B R C g (fun _ => orientedEmbedding τ (!o,0)) (j.natAdd 3) (indices (!o) j))
        (pullSlot m B R C g (fun _ => orientedEmbedding τ (r,0)) (j.natAdd 3) (indices r j)) =
      if o = r then e j r else 0) :
    ∃ d : Bool × Word → ℂ, (∀ i, d i ≠ 0) ∧ ∀ (i j : Bool × Word),
      middlePair C hC (pulledProjectedWord m B R C g τ (!i.1,i.2))
        (pulledProjectedWord m B R C g τ j) = if i = j then d i else 0 := by
  classical
  obtain ⟨κ,hκ,hQ⟩ := exists_coefficientCurveProductMiddlePairing_factor ℂ C hC
  let d₀ (i : Bool × Word) := algebraMap ℚ ℂ κ *
    ((∏ j, c j) * (∏ j : Fin 3, traceEntry m τ i.1 j (i.2 j))) *
      (∏ j : Fin 2, e j i.1)
  have hd₀ (i : Bool × Word) : d₀ i ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero ((map_ne_zero (algebraMap ℚ ℂ)).mpr hκ) ?_) ?_
    · apply mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => hc j))
      exact Finset.prod_ne_zero_iff.mpr
        (fun j _ => markedSixfoldTraceBinary_entry_ne_zero m (orientedEmbedding τ (i.1,j)) (i.2 j))
    · exact Finset.prod_ne_zero_iff.mpr (fun j _ => he j i.1)
  let a (i : Bool × Word) (π : Equiv.Perm (Fin 3)) :=
    coefficientCurveProductMiddleClass ℂ C (signedWordFactors m B R C g τ i.1 i.2 π)
  let b (i : Bool × Word) (π : Equiv.Perm (Fin 3)) := a (!i.1,i.2) π
  let s (π : Equiv.Perm (Fin 3)) := ((π.sign : ℤ) : ℂ)
  have hs (π : Equiv.Perm (Fin 3)) : s π * s π = 1 := by
    rcases Int.units_eq_one_or π.sign with h | h <;> norm_num [s,h]
  have hraw (i j : Bool × Word) (π ρ : Equiv.Perm (Fin 3)) :
      middlePair C hC (b i π) (a j ρ) = if i = j ∧ π = ρ then d₀ i else 0 := by
    rw [show middlePair C hC (b i π) (a j ρ) =
      (algebraMap ℚ ℂ) κ * ∏ k,
        slotPair C hC k (signedWordFactors m B R C g τ (!i.1) i.2 π k)
          (signedWordFactors m B R C g τ j.1 j.2 ρ k) from hQ _ _]
    have hfirst (k : Fin 3) :
        slotPair C hC (k.castAdd 2) (signedWordFactors m B R C g τ (!i.1) i.2 π (k.castAdd 2))
          (signedWordFactors m B R C g τ j.1 j.2 ρ (k.castAdd 2)) =
        if i.1 = j.1 ∧ π.symm k = ρ.symm k ∧ i.2 (π.symm k) = j.2 (ρ.symm k) then
          c k * traceEntry m τ j.1 (ρ.symm k) (j.2 (ρ.symm k)) else 0 := by
      simp only [signedWordFactors, Fin.append_left]
      have hl (labels : Fin 3 → Emb E) (l : Fin 2) :
          pullSlot m B R C g labels (k.castAdd 2) l =
            pullSlot m B R C g (fun _ => labels k) (k.castAdd 2) l :=
        congrArg ((pullback (g (k.castAdd 2)) 1).baseChange ℂ)
          (markedAuxiliarySlotFamily_left_congr (H m) B labels _ ε R σK k l rfl)
      rw [hl (fun x => orientedEmbedding τ (!i.1, π.symm x)),hl (fun x => orientedEmbedding τ (j.1, ρ.symm x))]
      exact hThree k i.1 j.1 (π.symm k) (ρ.symm k) (i.2 (π.symm k)) (j.2 (ρ.symm k))
    have hlast (k : Fin 2) :
        slotPair C hC (k.natAdd 3) (signedWordFactors m B R C g τ (!i.1) i.2 π (k.natAdd 3))
          (signedWordFactors m B R C g τ j.1 j.2 ρ (k.natAdd 3)) =
        if i.1 = j.1 then e k j.1 else 0 := by
      simp only [signedWordFactors, Fin.append_right]
      have hl (labels labels' : Fin 3 → Emb E) (l : Fin 2) :
          pullSlot m B R C g labels (k.natAdd 3) l = pullSlot m B R C g labels' (k.natAdd 3) l :=
        congrArg ((pullback (g (k.natAdd 3)) 1).baseChange ℂ)
          (markedAuxiliarySlotFamily_right_congr (H m) B labels labels' ε R σK k l)
      rw [hl (fun x => orientedEmbedding τ (!i.1,π.symm x)) (fun _ => orientedEmbedding τ (!i.1,0)),
        hl (fun x => orientedEmbedding τ (j.1,ρ.symm x)) (fun _ => orientedEmbedding τ (j.1,0))]
      exact hTwo k i.1 j.1
    let W (k : Fin 5) := slotPair C hC k
      (signedWordFactors m B R C g τ (!i.1) i.2 π k) (signedWordFactors m B R C g τ j.1 j.2 ρ k)
    change algebraMap ℚ ℂ κ * (∏ k, W k) = _
    rw [Fin.prod_univ_add (a := 3) (b := 2) W]
    have hL : (fun k : Fin 3 => W (k.castAdd 2)) = fun k =>
        if i.1 = j.1 ∧ π.symm k = ρ.symm k ∧ i.2 (π.symm k) = j.2 (ρ.symm k) then
          c k * traceEntry m τ j.1 (ρ.symm k) (j.2 (ρ.symm k)) else 0 := funext hfirst
    have hR : (fun k : Fin 2 => W (k.natAdd 3)) = fun k =>
        if i.1 = j.1 then e k j.1 else 0 := funext hlast
    rw [hL,hR,permutedWordProduct (traceEntry m τ) c e i j π ρ]
    split_ifs <;> simp [d₀,mul_assoc]
  refine ⟨fun i => (6 : ℂ)⁻¹ * d₀ i,fun i => mul_ne_zero (by norm_num) (hd₀ i),?_⟩
  intro i j
  have h := pairing_of_signed_exterior_averages (middlePair C hC) a b d₀ s hs hraw i j
  have hp : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by norm_num [Fintype.card_perm, Nat.factorial]
  simpa only [hp, Nat.cast_ofNat, pulledProjectedWord_eq_avg, a, b, s] using h

#print axioms exists_pulledProjectedWord_dual_pairing

/-- The dual pairings identify the normalized rational subspace inside
the compact curve product and make its actual middle pairing
nondegenerate there. -/
theorem exists_pulledNormalizedCube_of_dual_pairing
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3)
    (n : ℕ) (hn : 5 + n = 2 *
      (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.complexDimension)
    (hC : ∀ j, (C j).complexDimension = 1) (d : Bool × Word → ℂ) (hd : ∀ i, d i ≠ 0)
    (hQ : ∀ (i j : Bool × Word),
      middlePair C hC (pulledProjectedWord m B R C g τ (!i.1,i.2))
        (pulledProjectedWord m B R C g τ j) = if i = j then d i else 0) :
    let T := pullback (auxiliaryComparison C (curveFactorProjection C) B.abelianVariety R.abelianVariety g) 5
    let P := auxiliaryProduct B.abelianVariety R.abelianVariety
    ∃ D : Module.End ℚ (P.variety.rationalCohomology 5),
      let S := nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D
      let f := T.comp S.subtype
      ((S.subtype.baseChange ℂ).range =
        Submodule.span ℂ (Set.range fun i : Bool × Word => projectedOrientedWord B R τ i.1 i.2)) ∧
      Function.Injective f ∧
      ∀ x : S, (∀ y : S, pairing (productOfCurves C) 5 5
        (by rw [productOfCurves_complexDimension C hC]) (f y) (f x) = 0) → x = 0 := by
  classical
  let T := pullback (auxiliaryComparison C (curveFactorProjection C) B.abelianVariety R.abelianVariety g) 5
  let a := pulledProjectedWord m B R C g τ
  let b (i : Bool × Word) := a (!i.1,i.2)
  have ha := linearIndependent_of_dual_word_pairs (middlePair C hC) a b d hd hQ
  have hT : LinearIndependent ℂ (fun i : Bool × Word =>
      T.baseChange ℂ (projectedOrientedWord B R τ i.1 i.2)) := ha
  obtain ⟨D,hD,hi⟩ := exists_native_normalized_cube_detected_by_words R m B hK hE τ n hn T hT
  let S := nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D
  let f := T.comp S.subtype
  refine ⟨D,hD,hi,?_⟩
  have hR : (f.baseChange ℂ).range = Submodule.span ℂ (Set.range a) := by
    change ((T.comp S.subtype).baseChange ℂ).range = _
    rw [LinearMap.baseChange_comp,LinearMap.range_comp,hD,Submodule.map_span]
    apply congrArg (Submodule.span ℂ)
    ext z
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨projectedOrientedWord B R τ i.1 i.2,⟨i,rfl⟩,rfl⟩
  have hb (i : Bool × Word) : b i ∈ Submodule.span ℂ (Set.range a) :=
    Submodule.subset_span (Set.mem_range_self (!i.1,i.2))
  let Q := pairingLinear (productOfCurves C) 5 5 (by rw [productOfCurves_complexDimension C hC])
  exact rational_middle_nondegenerate_of_dual_word_pairs Q f hi a b d hR hb hd hQ

#print axioms exists_pulledNormalizedCube_of_dual_pairing

section CompareFactors

open AlgebraicGeometry

/-- The three copies of the covering curve and the two auxiliary
elliptic curves, in the order of the manuscript. -/
def auxiliaryCurveFactors (X : Variety) (Y : Fin 2 → Variety) : Fin 5 → Variety :=
  ![X,X,X,Y 0,Y 1]

/-- The factor maps from the actual cyclic cover and the two elliptic
models to the designated auxiliary abelian varieties. -/
def auxiliaryCurveMaps (X : Variety) (Y : Fin 2 → Variety)
    (f : X.toOver ⟶ B.abelianVariety.toOver) (q : ∀ i, (Y i).toOver ⟶ R.abelianVariety.toOver)
    (i : Fin 5) : (auxiliaryCurveFactors X Y i).toOver ⟶
      (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver := by
  refine Fin.cases f (fun i => ?_) i
  refine Fin.cases f (fun i => ?_) i
  refine Fin.cases f (fun i => ?_) i
  refine Fin.cases (q 0) (fun i => ?_) i
  exact Fin.cases (q 1) (fun j => j.elim0) i

/-- Permuting the first three slots preserves the specified curve in
each slot. The two elliptic curves keep their own indices. -/
theorem auxiliaryCurvePermutation_preserves_factor (X : Variety) (Y : Fin 2 → Variety)
    (π : Equiv.Perm (Fin 3)) (j : Fin 5) :
    auxiliaryCurveFactors X Y (auxiliaryCubePermutation π j) = auxiliaryCurveFactors X Y j := by
  refine Fin.addCases (m := 3) (n := 2) ?_ ?_ j
  · intro k
    rw [auxiliaryCubePermutation_castAdd]
    have hl (r : Fin 3) : auxiliaryCurveFactors X Y (r.castAdd 2) = X := by
      fin_cases r <;> rfl
    rw [hl, hl]
  · intro k
    rw [auxiliaryCubePermutation_natAdd]

/-- On the three covering-curve factors the comparison maps agree,
so the geometric permutations fix the normalized projected words on
the actual product of the covering and companion curves. -/
theorem auxiliaryPulledProjectedWord_fixed_by_permutation (X : Variety) (Y : Fin 2 → Variety)
    (f : X.toOver ⟶ B.abelianVariety.toOver) (q : ∀ i, (Y i).toOver ⟶ R.abelianVariety.toOver)
    (π : Equiv.Perm (Fin 3)) (i : Bool × Word) :
    let C := auxiliaryCurveFactors X Y
    let g := auxiliaryCurveMaps m B R X Y f q
    (pullback (curveProductPermutation C (auxiliaryCubePermutation π)
      (auxiliaryCurvePermutation_preserves_factor X Y π)) 5).baseChange ℂ
      (pulledProjectedWord m B R C g τ i) = pulledProjectedWord m B R C g τ i := by
  intro C g
  let A := auxiliaryFactor B.abelianVariety R.abelianVariety
  let toC (a b : Fin 5) (e : C b = C a) := eqToHom (congrArg (fun V : Variety => V.toOver) e)
  let toA (a b : Fin 5) (e : A b = A a) := eqToHom
    (congrArg (fun U : CMAbelianVariety.CM.AbelianVariety => U.toOver) e)
  have hBlock (a b : Fin 5) (ha : a.val < 3) (hb : b.val < 3)
      (hC : C b = C a) (hA : A b = A a) : toC a b hC ≫ g a = g b ≫ toA a b hA := by
    fin_cases a <;> fin_cases b
    all_goals norm_num at ha
    all_goals norm_num at hb
    all_goals exact (Category.id_comp f).trans (Category.comp_id f).symm
  have hSame (a b : Fin 5) (e : b = a) (hC : C b = C a) (hA : A b = A a) :
      toC a b hC ≫ g a = g b ≫ toA a b hA := by
    subst b
    exact (Category.id_comp (g a)).trans (Category.comp_id (g a)).symm
  apply pulledProjectedWord_invariant_under_curvePermutation m B R C g τ π
    (auxiliaryCurvePermutation_preserves_factor X Y π) _ i
  intro j
  refine Fin.addCases (m := 3) (n := 2) ?_ ?_ j
  · intro k
    have hb : (auxiliaryCubePermutation π (k.castAdd 2)).val < 3 := by
      rw [auxiliaryCubePermutation_castAdd]
      exact (π k).isLt
    exact hBlock _ _ k.isLt hb
      (auxiliaryCurvePermutation_preserves_factor X Y π _)
      (auxiliaryCubePermutation_preserves_factor B.abelianVariety R.abelianVariety π _)
  · intro k
    exact hSame _ _ (auxiliaryCubePermutation_natAdd π k)
      (auxiliaryCurvePermutation_preserves_factor X Y π _)
      (auxiliaryCubePermutation_preserves_factor B.abelianVariety R.abelianVariety π _)

#print axioms auxiliaryPulledProjectedWord_fixed_by_permutation

private theorem conjugate_oriented (r : Bool) (j : Fin 3) :
    conjugateEmbedding (orientedEmbedding τ (r,j)) = orientedEmbedding τ (!r,j) := by
  cases r <;> simp [orientedEmbedding,conjugateEmbedding_involutive]

private theorem conjugate_oriented_eq_iff (hK : finrank ℚ K = 2) (hE : finrank K E = 3)
    (o r : Bool) (u v : Fin 3) :
    orientedEmbedding τ (!o,u) = conjugateEmbedding (orientedEmbedding τ (r,v)) ↔
      o = r ∧ u = v := by
  rw [conjugate_oriented]
  constructor
  · intro h
    have hh : (!o,u) = (!r,v) := (orientedEmbeddingEquiv hK hE τ).injective h
    refine ⟨?_,congrArg Prod.snd hh⟩
    have e := congrArg Prod.fst hh
    cases o <;> cases r <;> simpa using e
  · rintro ⟨rfl,rfl⟩
    rfl

/-- For the actual comparison maps, a scaled trace pairing on the
covering curve and the nonzero degrees of the two elliptic maps give
the dual tests on the compact product. -/
theorem exists_dual_pairing_of_auxiliary_curve_maps
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3)
    (X : Variety) (Y : Fin 2 → Variety) (hX : X.complexDimension = 1)
    (hY : ∀ j, (Y j).complexDimension = 1) (hA : R.abelianVariety.variety.complexDimension = 1)
    (f : X.toOver ⟶ B.abelianVariety.toOver)
    (q : ∀ i, (Y i).toOver ⟶ R.abelianVariety.toOver)
    (s : ℚ) (hs : s ≠ 0)
    (hf : ∀ x y, pairing X 1 1 (by rw [hX]) (pullback f 1 (B.comparison x))
      (pullback f 1 (B.comparison y)) = s * m.auxiliaryTracePolarization.form x y)
    (hProper : ∀ j, IsProper (q j).left)
    (hGen : ∀ j, (q j).left (genericPoint (Y j).carrier) = genericPoint R.abelianVariety.variety.carrier)
    (hDeg : ∀ j, (q j).left.residueDegree (genericPoint (Y j).carrier) ≠ 0) :
    let L := auxiliaryCurveFactors X Y
    let p := auxiliaryCurveMaps m B R X Y f q
    ∃ hL : ∀ j, (L j).complexDimension = 1,
      ∃ d : Bool × Word → ℂ, (∀ i, d i ≠ 0) ∧ ∀ (i j : Bool × Word),
        middlePair L hL (pulledProjectedWord m B R L p τ (!i.1,i.2))
          (pulledProjectedWord m B R L p τ j) = if i = j then d i else 0 := by
  classical
  let L := auxiliaryCurveFactors X Y
  let p := auxiliaryCurveMaps m B R X Y f q
  have hL (j : Fin 5) : (L j).complexDimension = 1 := by
    fin_cases j
    · exact hX
    · exact hX
    · exact hX
    · exact hY 0
    · exact hY 1
  choose e he hEq using fun j => exists_markedEllipticCurvePullback_eigenpairing hK ε R
    (Y j) (hY j) hA (q j) (hProper j) (hGen j) (hDeg j) σK
  refine ⟨hL, exists_pulledProjectedWord_dual_pairing m B R L p τ hL
    (fun _ => (s : ℂ)) (fun _ => Rat.cast_ne_zero.mpr hs)
    (fun j o => e j (indices o j)) (fun j o => he j (indices o j)) ?_ ?_⟩
  · intro j o r u v k l
    let f' := (pullback f 1).baseChange ℂ
    let Q := LinearMap.BilinForm.baseChange ℂ (pairingLinear X 1 1 (by rw [hX]))
    have hAux :
        Q (f' (markedSixfoldEigenvector (H m) B (orientedEmbedding τ (!o,u)) k))
          (f' (markedSixfoldEigenvector (H m) B (orientedEmbedding τ (r,v)) l)) =
        if o = r ∧ u = v ∧ k = l then (s : ℂ) * traceEntry m τ r v l else 0 := by
      have h := markedSixfoldCurvePullback_eigenpairing m B X hX f s hf
        (orientedEmbedding τ (!o,u)) (orientedEmbedding τ (r,v)) k l
      have hCond :
          ((orientedEmbedding τ (!o,u) = conjugateEmbedding (orientedEmbedding τ (r,v))) ∧ k = l) ↔
            o = r ∧ u = v ∧ k = l := by
        rw [conjugate_oriented_eq_iff τ hK hE, and_assoc]
      simpa only [hCond,traceEntry,f',Q] using h
    fin_cases j <;> exact hAux
  · intro j o r
    have hChoice :
        (indices (!o) j = indices r j) ↔ o ≠ r := by
      cases o <;> cases r <;> simp [indices]
    have hAux :
        LinearMap.BilinForm.baseChange ℂ (pairingLinear (Y j) 1 1 (by rw [hY j]))
          ((pullback (q j) 1).baseChange ℂ (markedEllipticEigenvector ε R σK (indices (!o) j)))
          ((pullback (q j) 1).baseChange ℂ (markedEllipticEigenvector ε R σK (indices r j))) =
        if o = r then e j (indices r j) else 0 := by
      have hh := hEq j (indices (!o) j) (indices r j)
      change LinearMap.BilinForm.baseChange ℂ (pairingLinear (Y j) 1 1 (by rw [hY j])) _ _ = _
      by_cases h : o = r
      · rw [if_pos h]
        exact hh.trans (if_neg (fun hi => (hChoice.mp hi) h))
      · rw [if_neg h]
        exact hh.trans (if_pos (hChoice.mpr h))
    fin_cases j <;> exact hAux

#print axioms exists_dual_pairing_of_auxiliary_curve_maps

end CompareFactors

end

end Mumford.QuaternionHodgeStructure
