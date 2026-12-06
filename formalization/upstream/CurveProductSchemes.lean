import MumfordUpstream.NativeProjectiveProduct

/-! The right-associated scheme product of a tuple of projective curves. -/

namespace Mumford.Betti

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory OAI.AlgebraicGeometry
open Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false

def productOfCurves : {n : ℕ} → (Fin (n + 1) → Variety) → Variety
  | 0, C => C 0
  | n + 1, C => nativeProduct (C 0) (productOfCurves (n := n) (fun i => C i.succ))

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

end

end Mumford.Betti
