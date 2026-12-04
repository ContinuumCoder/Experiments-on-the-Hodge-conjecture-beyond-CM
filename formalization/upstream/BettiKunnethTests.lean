import MumfordUpstream.BettiProductNormalization

/-! # Exterior cups test rational Betti maps on an actual product -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Cohomology.Singular
open Products.CupCohomologyAlgebra
open Kunneth.CanonicalCohomology.Construction.CanonicalCohomologyKunneth
open Mumford.ExternalCupKoszul
open scoped DirectSum TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev DegreePairs := Kunneth.TensorHomologyD.Construction.TensorHomology.DegreePairs
private abbrev components (X Y : TopCat.{0}) (n : ℕ) (i : DegreePairs n) :=
  Betti X i.val.1 ⊗[ℚ] Betti Y i.val.2
private abbrev M := ModuleCat.of ℚ ℚ

private theorem cohomologyCast_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) {n m : ℕ}
    (h : n = m) (z : Betti Y n) :
    Functor.singularCohomologyPullback M f m (cohomologyCast (TopCat.toSSet.obj Y) M h z) =
      cohomologyCast (TopCat.toSSet.obj X) M h (Functor.singularCohomologyPullback M f n z) := by
  cases h
  rfl

private theorem productKunneth_lof {X Y : TopCat.{0}}
    [∀ n, FiniteDimensional ℚ ((Evaluation.singularScalarChains (R := ℚ) X).homology n)]
    [∀ n, FiniteDimensional ℚ ((Evaluation.singularScalarChains (R := ℚ) Y).homology n)]
    (d i j : ℕ) (hd : i + j = d) (x : Betti X i) (y : Betti Y j) :
    canonicalCohomologyEquiv (k := ℚ) X Y d
      (DirectSum.lof ℚ (DegreePairs d) (components X Y d) ⟨(i, j), hd⟩ (x ⊗ₜ[ℚ] y)) =
    cohomologyCast (TopCat.toSSet.obj (TopCat.of (X × Y))) M hd
      (externalCup TopCat.prodFst TopCat.prodSnd i j (x ⊗ₜ[ℚ] y)) := by
  subst d
  exact canonicalCohomologyEquiv_lof_add X Y i j x y

/-- A rational linear map out of a product Betti group is determined by
its values on the pure exterior cups in all compatible bidegrees. -/
theorem linearMap_ext_on_externalCup {X Y P : Variety} (first : P.toOver ⟶ X.toOver)
    (second : P.toOver ⟶ Y.toOver)
    (e : TopCat.of (X.analyticSpace × Y.analyticSpace) ≅ TopCat.of P.analyticSpace)
    (he₁ : e.hom ≫ pointsMap first = TopCat.prodFst (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace))
    (he₂ : e.hom ≫ pointsMap second = TopCat.prodSnd (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace))
    {U : Type*} [AddCommGroup U] [Module ℚ U] (d : ℕ)
    {F G : P.rationalCohomology d →ₗ[ℚ] U}
    (h : ∀ i j (hij : i + j = d) (a : X.rationalCohomology i) (b : Y.rationalCohomology j),
      let x := cohomologyCast (TopCat.toSSet.obj (TopCat.of P.analyticSpace)) M hij
        (externalCup (pointsMap first) (pointsMap second) i j (a ⊗ₜ[ℚ] b))
      F x = G x) : F = G := by
  let TX := TopCat.of X.analyticSpace
  let TY := TopCat.of Y.analyticSpace
  let TP := TopCat.of P.analyticSpace
  let := projectiveHomology_finite X
  let := projectiveHomology_finite Y
  let E := canonicalCohomologyEquiv (k := ℚ) TX TY d
  let L := (Functor.singularCohomologyPullback M e.inv d).hom
  have hL : Function.Surjective L := by
    intro z
    refine ⟨Functor.singularCohomologyPullback M e.hom d z, ?_⟩
    change (Functor.singularCohomologyPullback M e.hom d ≫ Functor.singularCohomologyPullback M e.inv d) z = z
    rw [← Functor.singularCohomologyPullback_comp, e.inv_hom_id, Functor.singularCohomologyPullback_id]
    rfl
  have h₁ : e.inv ≫ TopCat.prodFst (X := TX) (Y := TY) = pointsMap first := by
    rw [← he₁, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have h₂ : e.inv ≫ TopCat.prodSnd (X := TX) (Y := TY) = pointsMap second := by
    rw [← he₂, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := hL z
  obtain ⟨v, rfl⟩ := E.surjective w
  change F (L (E v)) = G (L (E v))
  induction v using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | of ij x =>
    rcases ij with ⟨⟨i, j⟩, hij⟩
    induction x using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [map_add, ha, hb]
    | tmul a b =>
      change F (L (E (DirectSum.of (components TX TY d) ⟨(i, j), hij⟩ (a ⊗ₜ[ℚ] b)))) = _
      have hex : E (DirectSum.of (components TX TY d) ⟨(i, j), hij⟩ (a ⊗ₜ[ℚ] b)) =
          cohomologyCast (TopCat.toSSet.obj (TopCat.of (TX × TY))) M hij
            (externalCup TopCat.prodFst TopCat.prodSnd i j (a ⊗ₜ[ℚ] b)) :=
        productKunneth_lof d i j hij a b
      rw [hex]
      change F (Functor.singularCohomologyPullback M e.inv d
        (cohomologyCast (TopCat.toSSet.obj (TopCat.of (TX × TY))) M hij
          (externalCup TopCat.prodFst TopCat.prodSnd i j (a ⊗ₜ[ℚ] b)))) =
        G (Functor.singularCohomologyPullback M e.inv d
          (cohomologyCast (TopCat.toSSet.obj (TopCat.of (TX × TY))) M hij
            (externalCup TopCat.prodFst TopCat.prodSnd i j (a ⊗ₜ[ℚ] b))))
      rw [cohomologyCast_pullback, externalCup_pullback, h₁, h₂]
      exact h i j hij a b

#print axioms linearMap_ext_on_externalCup

end

end Mumford.Betti
