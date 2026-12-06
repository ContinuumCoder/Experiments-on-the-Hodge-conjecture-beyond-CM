import MumfordUpstream.CurveSlantChains
import OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

/-! # Singular cochain integration on every open of a product -/

namespace MumfordUpstream.CurveSlantCochains

open CategoryTheory
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Kunneth.ProductModelsAs.Construction.ProductModels
open MumfordUpstream.CurveSlantChains

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev chains (X : TopCat.{0}) := (scalarChains ℚ).obj X
private abbrev cochains := Basic.singularCochains Q
private abbrev dual := ChainDual.singularDegreewiseChainDualEquiv Q

variable {C X Y : TopCat.{0}} (z : (chains C).X 2)

/-- Contract a singular cochain against the chosen curve chain. This is
defined on the actual cochains and can be applied before taking cohomology. -/
def integrate (X : TopCat.{0}) (n : ℕ) :
    (cochains (TopCat.of (C × X))).X (2 + n) ⟶ (cochains X).X n :=
  ModuleCat.ofHom ((dual X n).symm.toLinearMap.comp
    ((LinearMap.lcomp ℚ ℚ (crossTwo z X n).hom).comp (dual (TopCat.of (C × X)) (2 + n)).toLinearMap))

@[simp]
theorem evaluate_integrate (X : TopCat.{0}) (n : ℕ)
    (c : (cochains (TopCat.of (C × X))).X (2 + n)) (x : (chains X).X n) :
    dual X n (integrate z X n c) x = dual (TopCat.of (C × X)) (2 + n) c (crossTwo z X n x) := by
  exact LinearMap.congr_fun (LinearEquiv.apply_symm_apply (dual X n)
    ((dual (TopCat.of (C × X)) (2 + n) c).comp (crossTwo z X n).hom)) x

/-- A closed two-chain makes integration commute with the singular
coboundary on every positive adjacent pair including degrees zero and one. -/
theorem integrate_d (X : TopCat.{0}) (hz : (chains C).d 2 1 z = 0) (n : ℕ) :
    (cochains (TopCat.of (C × X))).d (2 + n) (2 + (n + 1)) ≫ integrate z X (n + 1) =
      integrate z X n ≫ (cochains X).d n (n + 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply (dual X (n + 1)).injective
  apply LinearMap.ext
  intro x
  change dual X (n + 1)
      (integrate z X (n + 1) ((cochains (TopCat.of (C × X))).d (2 + n) (2 + (n + 1)) c)) x =
    dual X (n + 1) ((cochains X).d n (n + 1) (integrate z X n c)) x
  rw [evaluate_integrate]
  have H := ChainDual.degreewiseChainDualEquiv_d (TopCat.toSSet.obj (TopCat.of (C × X))) Q
    (2 + n) (2 + (n + 1)) c
  have K := ChainDual.degreewiseChainDualEquiv_d (TopCat.toSSet.obj X) Q n (n + 1) (integrate z X n c)
  change dual (TopCat.of (C × X)) (2 + (n + 1))
      ((cochains (TopCat.of (C × X))).d (2 + n) (2 + (n + 1)) c) = _ at H
  change dual X (n + 1) ((cochains X).d n (n + 1) (integrate z X n c)) = _ at K
  rw [H, K]
  change dual (TopCat.of (C × X)) (2 + n) c
      ((chains (TopCat.of (C × X))).d (2 + (n + 1)) (2 + n) (crossTwo z X (n + 1) x)) =
    dual X n (integrate z X n c) ((chains X).d (n + 1) n x)
  rw [evaluate_integrate]
  exact congrArg (dual (TopCat.of (C × X)) (2 + n) c)
    (ConcreteCategory.congr_hom (crossTwo_boundary z X hz n) x)

/-- The degree-zero component annihilates the last differential into the
nonnegative part of the shifted source complex. -/
theorem integrate_d_zero (X : TopCat.{0}) (hz : (chains C).d 2 1 z = 0) :
    (cochains (TopCat.of (C × X))).d 1 2 ≫ integrate z X 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply (dual X 0).injective
  apply LinearMap.ext
  intro x
  change dual X 0 (integrate z X 0 ((cochains (TopCat.of (C × X))).d 1 2 c)) x = dual X 0 0 x
  rw [evaluate_integrate]
  have H := ChainDual.degreewiseChainDualEquiv_d (TopCat.toSSet.obj (TopCat.of (C × X))) Q 1 2 c
  change dual (TopCat.of (C × X)) 2 ((cochains (TopCat.of (C × X))).d 1 2 c) = _ at H
  rw [H]
  change dual (TopCat.of (C × X)) 1 c
      ((chains (TopCat.of (C × X))).d 2 1 (crossTwo z X 0 x)) = dual X 0 0 x
  have h := ConcreteCategory.congr_hom (crossTwo_boundary_zero z X hz) x
  change (chains (TopCat.of (C × X))).d 2 1 (crossTwo z X 0 x) = 0 at h
  rw [h, map_zero, map_zero, LinearMap.zero_apply]

/-- Integration commutes with pullback on actual cochains, hence in
particular with restriction to every smaller open of the base. -/
theorem integrate_natural (f : X ⟶ Y) (n : ℕ) :
    (Functor.singularPullback Q (productSpace.map ((𝟙 C, f) : (C, X) ⟶ (C, Y)))).f (2 + n) ≫
      integrate z X n = integrate z Y n ≫ (Functor.singularPullback Q f).f n := by
  let f' : TopCat.of (C × X) ⟶ TopCat.of (C × Y) := productSpace.map ((𝟙 C, f) : (C, X) ⟶ (C, Y))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply (dual X n).injective
  apply LinearMap.ext
  intro x
  change dual X n (integrate z X n ((Functor.singularPullback Q f').f (2 + n) c)) x =
      dual X n ((Functor.singularPullback Q f).f n (integrate z Y n c)) x
  rw [evaluate_integrate]
  have H := EvaluationNaturality.degreewiseChainDualEquiv_pullback Q (TopCat.toSSet.map f') (2 + n) c
  have K := EvaluationNaturality.degreewiseChainDualEquiv_pullback Q (TopCat.toSSet.map f) n (integrate z Y n c)
  change dual (TopCat.of (C × X)) (2 + n) ((Functor.singularPullback Q f').f (2 + n) c) = _ at H
  change dual X n ((Functor.singularPullback Q f).f n (integrate z Y n c)) = _ at K
  rw [H, K]
  change dual (TopCat.of (C × Y)) (2 + n) c (((scalarChains ℚ).map f').f (2 + n) (crossTwo z X n x)) =
    dual Y n (integrate z Y n c) (((scalarChains ℚ).map f).f n x)
  rw [evaluate_integrate]
  exact congrArg (dual (TopCat.of (C × Y)) (2 + n) c)
    (ConcreteCategory.congr_hom (crossTwo_natural z f n) x).symm

#print axioms integrate_d
#print axioms integrate_d_zero
#print axioms integrate_natural

end

end MumfordUpstream.CurveSlantCochains
