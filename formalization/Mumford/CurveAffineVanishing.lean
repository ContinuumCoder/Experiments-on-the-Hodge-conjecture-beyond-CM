import Mumford.CurveDerivedPushforward

/-!
# The affine-curve cohomological-dimension input to Leray

The two lower-tail hypercohomology vanishings in the degree-five Leray
calculation follow from ordinary higher cohomology vanishing for the
actual four lower direct-image sheaves, by their successive truncation
triangles.
-/

namespace Mumford.CurveAffineVanishing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Pretriangulated TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) Coeff).isRightAdjoint

local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).CommShift ℤ := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).IsTriangulated := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.IsTriangulated
  infer_instance

local instance {X S : TopCat.{0}} (f : X ⟶ S) : (rationalSheafPushforward f).Additive where
  map_add := by
    intro A B g h
    apply Sheaf.hom_ext
    apply NatTrans.ext
    rfl

private theorem rightDerived_isGE {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] (K : DerivedCategory.Plus C) (n : ℤ) [K.IsGE n] :
    (F.rightDerivedFunctorPlus.obj K).IsGE n := by
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K n
  let L' := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have hL' : L'.obj.IsStrictlyGE n := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj L.obj) n
    rwa [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
  let M := F.mapCochainComplexPlus.obj L'
  have hM : M.obj.IsStrictlyGE n := by
    rw [CochainComplex.isStrictlyGE_iff] at hL' ⊢
    intro i hi
    change IsZero (F.obj (L'.obj.X i))
    exact Functor.map_isZero F (hL' i hi)
  have hQ : (DerivedCategory.Plus.Q.obj M).IsGE n := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj M.obj).IsGE n
    infer_instance
  have : IsIso (F.rightDerivedFunctorPlusUnit.app L') := by dsimp [L']; infer_instance
  let eF : DerivedCategory.Plus.Q.obj M ≅ F.rightDerivedFunctorPlus.obj K :=
    asIso (F.rightDerivedFunctorPlusUnit.app L') ≪≫ F.rightDerivedFunctorPlus.mapIso e
  exact DerivedCategory.Plus.TStructure.t.isGE_of_iso eF n

private abbrev sheafT (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)

private abbrev Hs (S : TopCat.{0}) (n : ℤ) :=
  DerivedCategory.Plus.homologyFunctor (RationalSheaves S) n

private def lowerHomologyIso {S : TopCat.{0}} (K : DerivedCategory.Plus (RationalSheaves S)) (b q : ℤ) (hq : q < b) :
    (Hs S q).obj (((sheafT S).truncLT b).obj K) ≅ (Hs S q).obj K := by
  let t := sheafT S
  let B := (t.triangleLTGE b).obj K
  have hB := t.triangleLTGE_distinguished b K
  have h₁ : B.obj₃.IsGE b := by
    change ((t.truncGE b).obj K).IsGE b
    infer_instance
  have h₂ : B.invRotate.obj₁.IsGE (b + 1) := t.isGE_shift B.obj₃ b (-1) (b + 1) (by omega)
  have h₃ : (B.invRotate.obj₁⟦(1 : ℤ)⟧).IsGE b := t.isGE_shift B.invRotate.obj₁ (b + 1) 1 b (by omega)
  have hh : IsIso ((Hs S q).map B.mor₁) := homology_second_isIso_of_vanish (Hs S q) B.invRotate
    (inv_rot_of_distTriang _ hB)
    (DerivedCategory.Plus.isZero_homology_of_isGE _ (b + 1) q (by omega))
    (DerivedCategory.Plus.isZero_homology_of_isGE _ b q hq)
  exact asIso ((Hs S q).map B.mor₁)

private def upperHomologyIso {S : TopCat.{0}} (K : DerivedCategory.Plus (RationalSheaves S)) (b : ℤ) :
    (Hs S b).obj K ≅ (Hs S b).obj (((sheafT S).truncGE b).obj K) := by
  let t := sheafT S
  let B := (t.triangleLTGE b).obj K
  have hB := t.triangleLTGE_distinguished b K
  have h₁ : B.obj₁.IsLE (b - 1) := by
    change ((t.truncLT b).obj K).IsLE (b - 1)
    infer_instance
  have h₂ : (B.obj₁⟦(1 : ℤ)⟧).IsLE (b - 2) := t.isLE_shift B.obj₁ (b - 1) 1 (b - 2) (by omega)
  have hh : IsIso ((Hs S b).map B.mor₂) := homology_second_isIso_of_vanish (Hs S b) B hB
    (DerivedCategory.Plus.isZero_homology_of_isLE _ (b - 1) b (by omega))
    (DerivedCategory.Plus.isZero_homology_of_isLE _ (b - 2) b (by omega))
  exact asIso ((Hs S b).map B.mor₂)

/-- For a bounded nonnegative rational sheaf complex, vanishing of the
ordinary sheaf cohomology groups in the indicated total degree implies
vanishing of hypercohomology in that degree. -/
theorem hypercohomology_isZero_of_diagonal {S : TopCat.{0}}
    (K : DerivedCategory.Plus (RationalSheaves S)) (b : ℕ) (n : ℤ)
    (hGE : K.IsGE 0) (hLE : K.IsLE (b : ℤ))
    (h : ∀ q : ℕ, q ≤ b → IsZero (rationalSheafCohomology S (n - (q : ℤ)) ((Hs S (q : ℤ)).obj K))) :
    IsZero ((rationalHypercohomology S n).obj K) := by
  induction b generalizing K with
  | zero =>
    let : K.IsLE 0 := hLE
    let E := (rationalHypercohomology S n).mapIso (singleDegreeIso K 0) ≪≫
      degreeOfSheafPlacedIso S ((Hs S 0).obj K) 0 n (n - 0) (by omega)
    exact (h 0 (by omega)).of_iso E
  | succ b ih =>
    let t := sheafT S
    let m : ℤ := ((b + 1 : ℕ) : ℤ)
    let B := (t.triangleLTGE m).obj K
    have hB := t.triangleLTGE_distinguished m K
    let L := (t.truncLT m).obj K
    let U := (t.truncGE m).obj K
    have hLg : L.IsGE 0 := by dsimp [L]; infer_instance
    have hLl : L.IsLE (b : ℤ) := by
      have e : (b : ℤ) = m - 1 := by dsimp [m]; omega
      rw [e]
      dsimp [L]
      infer_instance
    have hUg : U.IsGE m := by dsimp [U]; infer_instance
    have hm : t.IsLE K m := hLE
    have hUl : U.IsLE m := by
      change t.IsLE ((t.truncGE m).obj K) m
      infer_instance
    have hzL : IsZero ((rationalHypercohomology S n).obj L) := ih L hLg hLl (by
      intro q hq
      let e := (rationalHypercohomology S (n - (q : ℤ))).mapIso
        ((DerivedCategory.Plus.singleFunctor (RationalSheaves S) 0).mapIso
          (lowerHomologyIso K m q (by dsimp [m]; omega)))
      exact (h q (by omega)).of_iso e)
    let E := (rationalHypercohomology S n).mapIso (singleDegreeIso U m) ≪≫
      degreeOfSheafPlacedIso S ((Hs S m).obj U) m n (n - m) (by omega) ≪≫
      (rationalHypercohomology S (n - m)).mapIso ((DerivedCategory.Plus.singleFunctor (RationalSheaves S) 0).mapIso
        (upperHomologyIso K m).symm)
    have hzU : IsZero ((rationalHypercohomology S n).obj U) := (h (b + 1) (by omega)).of_iso E
    let Γ := derivedRationalGlobalSections S
    let H := DerivedCategory.Plus.homologyFunctor Coeff n
    let Δ := Γ.mapTriangle.obj B
    have hΔ := Γ.map_distinguished _ hB
    let A := (shortComplexOfDistTriangle Δ hΔ).map H
    have hex : A.Exact := H.map_distinguished_exact Δ hΔ
    have hz : A.f = 0 := hzL.eq_of_src _ _
    have hm : Mono A.g := (A.exact_iff_mono hz).mp hex
    exact hzU.of_mono A.g

/-- The part of the lower direct image strictly below degree (n-1). -/
abbrev lowerDirectImageTailAt {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) :=
  ((sheafT S).truncLT ((n : ℤ) - 1)).obj (((sheafT S).truncLT (n : ℤ)).obj (directImageConstant f))

/-- Ordinary local-system vanishing gives the affine Leray tail bound in
every degree at least two, including the divisor terms in degree three. -/
theorem lowerTailAt_isZero_of_dimensionOne {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ (q : ℕ), q + 2 ≤ n → ∀ (p : ℤ), 2 ≤ p →
      IsZero (rationalSheafCohomology S p ((Hs S (q : ℤ)).obj (directImageConstant f)))) :
    IsZero ((rationalHypercohomology S (n : ℤ)).obj (lowerDirectImageTailAt f n)) ∧
      IsZero ((rationalHypercohomology S ((n : ℤ) + 1)).obj (lowerDirectImageTailAt f n)) := by
  let K := directImageConstant f
  let t := sheafT S
  let A := (t.truncLT (n : ℤ)).obj K
  let B := lowerDirectImageTailAt f n
  have hConst : (constantRationalComplex X).IsGE 0 := inferInstanceAs
    (((DerivedCategory.Plus.singleFunctor _ 0).obj (constantRationalSheaf X)).IsGE 0)
  have hK : K.IsGE 0 := rightDerived_isGE (rationalSheafPushforward f) (constantRationalComplex X) 0
  have hA : A.IsGE 0 := by dsimp [A]; infer_instance
  have hB : B.IsGE 0 := by change ((t.truncLT ((n : ℤ) - 1)).obj A).IsGE 0; infer_instance
  have hBL : B.IsLE ((n - 2 : ℕ) : ℤ) := by
    rw [show ((n - 2 : ℕ) : ℤ) = ((n : ℤ) - 1) - 1 by omega]
    change ((t.truncLT ((n : ℤ) - 1)).obj A).IsLE (((n : ℤ) - 1) - 1)
    infer_instance
  have hdn (k : ℤ) (hk : (n : ℤ) ≤ k) (q : ℕ) (hq : q ≤ n - 2) :
      IsZero (rationalSheafCohomology S (k - (q : ℤ)) ((Hs S (q : ℤ)).obj B)) := by
    let e := lowerHomologyIso A ((n : ℤ) - 1) q (by omega) ≪≫ lowerHomologyIso K (n : ℤ) q (by omega)
    exact (h q (by omega) (k - (q : ℤ)) (by omega)).of_iso
      ((rationalHypercohomology S (k - (q : ℤ))).mapIso ((DerivedCategory.Plus.singleFunctor (RationalSheaves S) 0).mapIso e))
  exact ⟨hypercohomology_isZero_of_diagonal B (n - 2) n hB hBL (hdn n le_rfl),
    hypercohomology_isZero_of_diagonal B (n - 2) ((n : ℤ) + 1) hB hBL (hdn ((n : ℤ) + 1) (by omega))⟩

/-- The two tail vanishings used for the degree-five case. -/
theorem lowerTail_isZero_of_dimensionOne {X S : TopCat.{0}} (f : X ⟶ S)
    (h : ∀ (q : ℕ), q ≤ 3 → ∀ (p : ℤ), 2 ≤ p →
      IsZero (rationalSheafCohomology S p ((Hs S (q : ℤ)).obj (directImageConstant f)))) :
    IsZero ((rationalHypercohomology S 5).obj (lowerDirectImageTail f)) ∧
      IsZero ((rationalHypercohomology S 6).obj (lowerDirectImageTail f)) :=
  lowerTailAt_isZero_of_dimensionOne f 5 (by decide) (fun q hq => h q (by omega))

#print axioms hypercohomology_isZero_of_diagonal
#print axioms lowerTailAt_isZero_of_dimensionOne
#print axioms lowerTail_isZero_of_dimensionOne

end

end Mumford.CurveAffineVanishing
