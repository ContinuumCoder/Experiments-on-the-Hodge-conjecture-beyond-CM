import MumfordUpstream.CurveProductCoefficientPairing
import MumfordUpstream.NativeAuxiliarySlotIndependence
import MumfordUpstream.FivefoldAbelianComparison
import MumfordUpstream.CurveTransposeComposition

/-! The normalized auxiliary words pull back to products of their
first-cohomology classes on the chosen curve factors. -/

namespace Mumford.Betti

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.GeometricCorrespondences Mumford.AbelianProducts
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

variable (K : Type*) [Field K] [Algebra ℚ K]

private abbrev H (X : Variety) (n : ℕ) := K ⊗[ℚ] X.rationalCohomology n

private theorem coefficientNativeExternalCup_pullback {X Y X' Y' : Variety}
    (f : X'.toOver ⟶ X.toOver) (g : Y'.toOver ⟶ Y.toOver)
    (h : (nativeProduct X' Y').toOver ⟶ (nativeProduct X Y).toOver)
    (hf : h ≫ nativeProductFst X Y = nativeProductFst X' Y' ≫ f)
    (hg : h ≫ nativeProductSnd X Y = nativeProductSnd X' Y' ≫ g)
    (p q : ℕ) (a : H K X p) (b : H K Y q) :
    (pullback h (p + q)).baseChange K (coefficientNativeExternalCup K X Y p q a b) =
      coefficientNativeExternalCup K X' Y' p q ((pullback f p).baseChange K a)
        ((pullback g q).baseChange K b) := by
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | tmul c a =>
    induction b using TensorProduct.inductionOn with
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | tmul d b =>
      simp only [coefficientNativeExternalCup_tmul,LinearMap.baseChange_tmul]
      exact congrArg (fun z => (c * d) ⊗ₜ[ℚ] z)
        (pullback_externalCup_distributes (nativeProductFst X' Y') (nativeProductSnd X' Y')
          (nativeProductFst X Y) (nativeProductSnd X Y) f g h hf hg p q a b)

private theorem baseChange_pullback_degreeCast {X Y : Variety} (g : X.toOver ⟶ Y.toOver)
    {p q : ℕ} (h : p = q) (a : H K Y p) :
    (pullback g q).baseChange K ((degreeCast Y h).baseChange K a) =
      (degreeCast X h).baseChange K ((pullback g p).baseChange K a) := by
  subst q
  have hX : degreeCast X (rfl : p = p) = LinearMap.id := rfl
  have hY : degreeCast Y (rfl : p = p) = LinearMap.id := rfl
  simp only [hX,hY,LinearMap.baseChange_id,LinearMap.id_apply]

/-- The geometric projections of the right-associated product of
curves. The convention agrees with the order of the exterior cups. -/
def curveFactorProjection : {n : ℕ} → (C : Fin (n + 1) → Variety) →
    ∀ i, (productOfCurves C).toOver ⟶ (C i).toOver
  | 0, C => Fin.cases (𝟙 (C 0).toOver) (fun i => Fin.elim0 i)
  | n + 1, C =>
    let Y := productOfCurves (n := n) (fun i => C i.succ)
    Fin.cases (nativeProductFst (C 0) Y)
      (fun i => nativeProductSnd (C 0) Y ≫ curveFactorProjection (fun j => C j.succ) i)

/-- Combine morphisms to the individual factors of a curve product. -/
def curveProductLift {X : CategoryTheory.Over Foundations.Scheme.ProjectiveSpace.complexBase} :
    {n : ℕ} → (C : Fin (n + 1) → Variety) →
    (∀ i, X ⟶ (C i).toOver) → (X ⟶ (productOfCurves C).toOver)
  | 0, _, f => f 0
  | n + 1, C, f => lift (f 0)
      (curveProductLift (fun i : Fin (n + 1) => C i.succ) (fun i => f i.succ))

@[reassoc] theorem curveProductLift_projection
    {X : CategoryTheory.Over Foundations.Scheme.ProjectiveSpace.complexBase} {n : ℕ}
    (C : Fin (n + 1) → Variety) (f : ∀ i, X ⟶ (C i).toOver) (i : Fin (n + 1)) :
    curveProductLift C f ≫ curveFactorProjection C i = f i := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact Category.comp_id (f 0)
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact lift_fst _ _
    · let C' := fun i : Fin (n + 1) => C i.succ
      let u := curveProductLift C' (fun i => f i.succ)
      change lift (f 0) u ≫ (nativeProductSnd (C 0) (productOfCurves C') ≫ curveFactorProjection C' j) =
        f j.succ
      rw [← Category.assoc, lift_snd]
      exact ih _ _ _

/-- Permute equal factors on the actual right-associated product. -/
def curveProductPermutation {n : ℕ} (C : Fin (n + 1) → Variety)
    (π : Equiv.Perm (Fin (n + 1))) (h : ∀ i, C (π i) = C i) :
    (productOfCurves C).toOver ⟶ (productOfCurves C).toOver :=
  curveProductLift C (fun i =>
    curveFactorProjection C (π i) ≫ eqToHom (congrArg (fun X : Variety => X.toOver) (h i)))

theorem curveProductPermutation_projection {n : ℕ} (C : Fin (n + 1) → Variety)
    (π : Equiv.Perm (Fin (n + 1))) (h : ∀ i, C (π i) = C i) (i : Fin (n + 1)) :
    curveProductPermutation C π h ≫ curveFactorProjection C i =
      curveFactorProjection C (π i) ≫ eqToHom (congrArg (fun X : Variety => X.toOver) (h i)) :=
  curveProductLift_projection _ _ _

/-- Apply a morphism in each factor of the right-associated curve product. -/
def curveProductMap : {n : ℕ} → (C D : Fin (n + 1) → Variety) →
    (∀ i, (C i).toOver ⟶ (D i).toOver) →
    ((productOfCurves C).toOver ⟶ (productOfCurves D).toOver)
  | 0, _, _, f => f 0
  | n + 1, C, D, f =>
    let Y := productOfCurves (n := n) (fun i => C i.succ)
    lift (nativeProductFst (C 0) Y ≫ f 0)
      (nativeProductSnd (C 0) Y ≫
        curveProductMap (fun i => C i.succ) (fun i => D i.succ) (fun i => f i.succ))

/-- A pullback along the product of curve maps applies the degree-one
pullbacks separately, in the order of the exterior cup. -/
theorem curveProductMap_pullback_middleClass {n : ℕ} (C D : Fin (n + 1) → Variety)
    (f : ∀ i, (C i).toOver ⟶ (D i).toOver) (a : ∀ i, H K (D i) 1) :
    (pullback (curveProductMap C D f) (n + 1)).baseChange K
        (coefficientCurveProductMiddleClass K D a) =
      coefficientCurveProductMiddleClass K C (fun i => (pullback (f i) 1).baseChange K (a i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let C' := fun i : Fin (n + 1) => C i.succ
    let D' := fun i : Fin (n + 1) => D i.succ
    let Y := productOfCurves C'
    let Z := productOfCurves D'
    let g : (nativeProduct (C 0) Y).toOver ⟶ (nativeProduct (D 0) Z).toOver :=
      curveProductMap C D f
    let f' := curveProductMap C' D' (fun i => f i.succ)
    let e : 1 + (n + 1) = n + 2 := by omega
    let a' := coefficientCurveProductMiddleClass K D' (fun i => a i.succ)
    let b (i : Fin (n + 2)) := (pullback (f i) 1).baseChange K (a i)
    change (pullback g (n + 2)).baseChange K
      ((degreeCast (nativeProduct (D 0) Z) e).baseChange K
        (coefficientNativeExternalCup K (D 0) Z 1 (n + 1) (a 0) a')) =
      (degreeCast (nativeProduct (C 0) Y) e).baseChange K
        (coefficientNativeExternalCup K (C 0) Y 1 (n + 1) (b 0)
          (coefficientCurveProductMiddleClass K C' (fun i => b i.succ)))
    rw [baseChange_pullback_degreeCast K g e]
    rw [coefficientNativeExternalCup_pullback K (f 0) f' g (lift_fst _ _) (lift_snd _ _)]
    rw [show (pullback f' (n + 1)).baseChange K a' =
      coefficientCurveProductMiddleClass K C' (fun i => b i.succ) from ih _ _ _ _]

/-- The character of an ordered exterior cup is the product of the
characters of its factors. -/
theorem coefficientCurveProductMiddleClass_smul {n : ℕ} (C : Fin (n + 1) → Variety)
    (c : Fin (n + 1) → K) (a : ∀ i, H K (C i) 1) :
    coefficientCurveProductMiddleClass K C (fun i => c i • a i) =
      (∏ i, c i) • coefficientCurveProductMiddleClass K C a := by
  induction n with
  | zero => simp [coefficientCurveProductMiddleClass]
  | succ n ih =>
    let Y := productOfCurves (fun i : Fin (n + 1) => C i.succ)
    let e : 1 + (n + 1) = n + 2 := by omega
    let P := (degreeCast (nativeProduct (C 0) Y) e).baseChange K
    let T := coefficientNativeExternalCup K (C 0) Y 1 (n + 1)
    let b := coefficientCurveProductMiddleClass K (fun i : Fin (n + 1) => C i.succ)
    change P (T (c 0 • a 0) (b (fun i => c i.succ • a i.succ))) =
      (∏ i, c i) • P (T (a 0) (b (fun i => a i.succ)))
    rw [Fin.prod_univ_succ]
    unfold b
    rw [ih (fun i => C i.succ) (fun i => c i.succ) (fun i => a i.succ)]
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [mul_comm]

private def mapCurveProduct : {n : ℕ} → (C : Fin (n + 1) → Variety) →
    (A : Fin (n + 1) → AbelianVariety) →
    (∀ i, (C i).toOver ⟶ (A i).toOver) → ((productOfCurves C).toOver ⟶ (finiteProduct n A).toOver)
  | 0, _, _, g => g 0
  | n + 1, C, A, g =>
    let Y := productOfCurves (n := n) (fun i => C i.succ)
    lift (nativeProductFst (C 0) Y ≫ g 0)
      (nativeProductSnd (C 0) Y ≫ mapCurveProduct (fun i => C i.succ) (fun i => A i.succ)
        (fun i => g i.succ))

private theorem mapCurveProduct_proj {n : ℕ} (C : Fin (n + 1) → Variety)
    (A : Fin (n + 1) → AbelianVariety) (g : ∀ i, (C i).toOver ⟶ (A i).toOver)
    (i : Fin (n + 1)) :
    mapCurveProduct C A g ≫ factorProjection n A i = curveFactorProjection C i ≫ g i := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change g 0 ≫ 𝟙 (A 0).toOver = 𝟙 (C 0).toOver ≫ g 0
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [mapCurveProduct,factorProjection,curveFactorProjection]
    · let Y := productOfCurves (fun i => C i.succ)
      let A' := fun i : Fin (n + 1) => A i.succ
      let g' := mapCurveProduct (fun i => C i.succ) A' (fun i => g i.succ)
      let q := nativeProductSnd (C 0) Y
      change mapCurveProduct C A g ≫ (snd _ _ ≫ factorProjection n A' j) =
        (q ≫ curveFactorProjection (fun i => C i.succ) j) ≫ g j.succ
      rw [← Category.assoc, show mapCurveProduct C A g ≫ snd _ _ = q ≫ g' from lift_snd _ _,
        Category.assoc,show g' ≫ factorProjection n A' j =
          curveFactorProjection (fun i => C i.succ) j ≫ g j.succ from ih _ _ _ _,
        ← Category.assoc]

private theorem mapCurveProduct_pullback_word {n : ℕ} (C : Fin (n + 1) → Variety)
    (A : Fin (n + 1) → AbelianVariety) (g : ∀ i, (C i).toOver ⟶ (A i).toOver)
    (v : ∀ i, H K (A i).variety 1) :
    (pullback (mapCurveProduct C A g) (n + 1)).baseChange K (nativeH1ProductClass K n A v) =
      coefficientCurveProductMiddleClass K C (fun i => (pullback (g i) 1).baseChange K (v i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let Y := productOfCurves (fun i => C i.succ)
    let Z := (finiteProduct n (fun i => A i.succ)).variety
    let f : (nativeProduct (C 0) Y).toOver ⟶
        (nativeProduct (A 0).variety Z).toOver := mapCurveProduct C A g
    let g' := mapCurveProduct (fun i => C i.succ) (fun i => A i.succ) (fun i => g i.succ)
    let e : 1 + (n + 1) = n + 2 := by omega
    let href : H K Z (n + 1) := nativeH1ProductClass K n (fun i => A i.succ) (fun i => v i.succ)
    let v' (i : Fin (n + 2)) := (pullback (g i) 1).baseChange K (v i)
    change (pullback f (n + 2)).baseChange K
      ((degreeCast (nativeProduct (A 0).variety Z) e).baseChange K
        (coefficientNativeExternalCup K (A 0).variety Z 1 (n + 1) (v 0) href)) =
      (degreeCast (nativeProduct (C 0) Y) e).baseChange K
        (coefficientNativeExternalCup K (C 0) Y 1 (n + 1) (v' 0)
          (coefficientCurveProductMiddleClass K (fun i => C i.succ) (fun i => v' i.succ)))
    rw [baseChange_pullback_degreeCast K f e]
    rw [coefficientNativeExternalCup_pullback K (g 0) g' f (lift_fst _ _) (lift_snd _ _)]
    rw [show (pullback g' (n + 1)).baseChange K href =
      coefficientCurveProductMiddleClass K (fun i => C i.succ) (fun i => v' i.succ) from
        ih _ _ _ _]

/-- In the product model of Proposition 2.1 the actual comparison
pullback of each complex word is the exterior cup of the five factor
pullbacks. This applies before taking the normalized signed average. -/
theorem auxiliaryComparison_pullback_curveProductWord (C : Fin 5 → Variety) (B E : AbelianVariety)
    (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B E i).toOver)
    (v : ∀ i, H K (auxiliaryFactor B E i).variety 1) :
    (pullback (auxiliaryComparison C (curveFactorProjection C) B E g) 5).baseChange K
        (nativeH1ProductClass K 4 (auxiliaryFactor B E) v) =
      coefficientCurveProductMiddleClass K C (fun i => (pullback (g i) 1).baseChange K (v i)) := by
  have h : auxiliaryComparison C (curveFactorProjection C) B E g =
      mapCurveProduct C (auxiliaryFactor B E) g := by
    apply (finiteProductIsLimit 4 (auxiliaryFactor B E)).hom_ext
    intro i
    exact (auxiliaryComparison_proj C (curveFactorProjection C) B E g i.as).trans
      (mapCurveProduct_proj C (auxiliaryFactor B E) g i.as).symm
  rw [h]
  exact mapCurveProduct_pullback_word K C (auxiliaryFactor B E) g v

#print axioms auxiliaryComparison_pullback_curveProductWord
#print axioms curveProductMap_pullback_middleClass
#print axioms coefficientCurveProductMiddleClass_smul

end

end Mumford.Betti
