import OAI.AlgebraicTopology.Products.CupCohomology

/-! # Cup with a relative surface cycle on genuine singular cochains -/

namespace MumfordUpstream.CurveFamilyCycleCochainCup

open CategoryTheory
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.Cup OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev mul : Q →ₗ[ℚ] Q →ₗ[ℚ] Q := LinearMap.mul ℚ ℚ

variable {X Y : TopCat.{0}} (γ : (K X).X 4)

/-- Multiplication by a degree-four representative of the surface cycle.
Keeping the actual cochains makes the operation natural on open sets. -/
def cupSurface (n : ℕ) : (K X).X n ⟶ (K X).X (4 + n) :=
  ModuleCat.ofHom {
    toFun := singularCup X γ
    map_add' := cupWith_add_right (TopCat.toSSet.obj X) mul γ
    map_smul' := fun r z => cupWith_smul_right (TopCat.toSSet.obj X) mul r γ z }

/-- No sign change occurs in the differential for a surface cocycle. -/
theorem cupSurface_d (hγ : (K X).d 4 5 γ = 0) (n : ℕ) :
    cupSurface γ n ≫ (K X).d (4 + n) (4 + (n + 1)) =
      (K X).d n (n + 1) ≫ cupSurface γ (n + 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (K X).d (4 + n) (4 + (n + 1)) (singularCup X γ a) =
    singularCup X γ ((K X).d n (n + 1) a)
  have H := cupWith_coboundary (TopCat.toSSet.obj X) mul γ a
  change (K X).d (4 + n) (4 + (n + 1)) (singularCup X γ a) =
    cochainCast (TopCat.toSSet.obj X) Q (by omega : 5 + n = 4 + n + 1)
      (singularCup X ((K X).d 4 5 γ) a) +
      ((-1 : ℤ) ^ 4) • singularCup X γ ((K X).d n (n + 1) a) at H
  rw [hγ] at H
  change _ = cochainCast (TopCat.toSSet.obj X) Q _ (cupWith _ mul 0 a) +
    ((-1 : ℤ) ^ 4) • singularCup X γ ((K X).d n (n + 1) a) at H
  rw [cupWith_zero_left, map_zero, zero_add] at H
  simpa using H

/-- The multiplication map commutes with pullback of both its arguments.
This includes restriction of one chosen representative on the whole family
to all inverse images of opens in the base. -/
theorem cupSurface_natural (f : Y ⟶ X) (n : ℕ) :
    cupSurface γ n ≫ (Functor.singularPullback Q f).f (4 + n) =
      (Functor.singularPullback Q f).f n ≫
        cupSurface ((Functor.singularPullback Q f).f 4 γ) n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun a => cupWith_pullback (TopCat.toSSet.map f) mul γ a

/-- Applying the cochain operation to genuine cocycles induces the
ordinary Betti cup with the class of the surface family. -/
theorem cupSurface_class (γ : cochainCocycles (K X) 4) (n : ℕ) (a : cochainCocycles (K X) n) :
    cochainClass (K X) (4 + n)
      (cocycleCupWith (TopCat.toSSet.obj X) mul 4 n γ a) =
      singularCohomologyCup X 4 n (cochainClass (K X) 4 γ) (cochainClass (K X) n a) := by
  exact (cohomologyCupWith_class_class (TopCat.toSSet.obj X) mul γ a).symm

#print axioms cupSurface_d
#print axioms cupSurface_natural
#print axioms cupSurface_class

end

end MumfordUpstream.CurveFamilyCycleCochainCup
