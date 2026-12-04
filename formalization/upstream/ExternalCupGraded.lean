import MumfordUpstream.ExternalCupKoszul

/-! # The Koszul rule for arbitrary exterior Betti degrees -/

namespace Mumford.ExternalCupKoszul

open CategoryTheory OAI.AlgebraicTopology
open Products.CupCohomology Products.CupCohomologyAlgebra
open Cohomology.Singular.Functor
open scoped TensorProduct

noncomputable section

private abbrev castDegree (Z : TopCat.{0}) {p q : ℕ} (h : p = q) :=
  cohomologyCast (TopCat.toSSet.obj Z) (ModuleCat.of ℚ ℚ) h

private theorem castDegree_comp (Z : TopCat.{0}) {i j k : ℕ}
    (h₁ : i = j) (h₂ : j = k) (x : Betti Z i) :
    castDegree Z h₂ (castDegree Z h₁ x) = castDegree Z (h₁.trans h₂) x := by
  cases h₁
  cases h₂
  rfl

private theorem cup_cast_left (Z : TopCat.{0}) {p p' : ℕ} (q : ℕ) (h : p = p')
    (a : Betti Z p) (b : Betti Z q) :
    singularCohomologyCup Z p' q (castDegree Z h a) b =
      castDegree Z (congrArg (· + q) h) (singularCohomologyCup Z p q a b) := by
  cases h
  rfl

private theorem cast_cup_right (Z : TopCat.{0}) {q q' n : ℕ} (p : ℕ) (h : q = q')
    (hn : p + q' = n) (a : Betti Z p) (b : Betti Z q) :
    castDegree Z hn (singularCohomologyCup Z p q' a (castDegree Z h b)) =
      castDegree Z ((congrArg (p + ·) h).trans hn) (singularCohomologyCup Z p q a b) := by
  cases h
  rfl

private theorem cup_assoc_here (Z : TopCat.{0}) {p q r : ℕ}
    (a : Betti Z p) (b : Betti Z q) (c : Betti Z r) :
    castDegree Z (Nat.add_assoc p q r)
      (singularCohomologyCup Z (p + q) r (singularCohomologyCup Z p q a b) c) =
      singularCohomologyCup Z p (q + r) a (singularCohomologyCup Z q r b c) :=
  cohomologyCup_assoc (TopCat.toSSet.obj Z) a b c

private theorem cast_cup_assoc (Z : TopCat.{0}) {p q r n : ℕ}
    (h₁ : (p + q) + r = n) (h₂ : p + (q + r) = n)
    (a : Betti Z p) (b : Betti Z q) (c : Betti Z r) :
    castDegree Z h₁ (singularCohomologyCup Z (p + q) r (singularCohomologyCup Z p q a b) c) =
      castDegree Z h₂ (singularCohomologyCup Z p (q + r) a (singularCohomologyCup Z q r b c)) := by
  rw [← cup_assoc_here, castDegree_comp]

/-- Multiplication of two actual exterior products has the standard Koszul
sign in arbitrary bidegrees. Equality transport only changes total degree notation. -/
theorem cup_external_mul_external {X Y Z : TopCat.{0}} (f : Z ⟶ X) (g : Z ⟶ Y) (p q r s : ℕ)
    (a : Betti X p) (b : Betti Y q) (c : Betti X r) (d : Betti Y s) :
    castDegree Z (add_add_add_comm p q r s)
      (singularCohomologyCup Z (p + q) (r + s)
        (externalCup f g p q (a ⊗ₜ[ℚ] b)) (externalCup f g r s (c ⊗ₜ[ℚ] d))) =
      (-1 : ℚ) ^ (q * r) • externalCup f g (p + r) (q + s)
        (singularCohomologyCup X p r a c ⊗ₜ[ℚ] singularCohomologyCup Y q s b d) := by
  let u := singularCohomologyPullback (ModuleCat.of ℚ ℚ) f p a
  let v := singularCohomologyPullback (ModuleCat.of ℚ ℚ) g q b
  let w := singularCohomologyPullback (ModuleCat.of ℚ ℚ) f r c
  let t := singularCohomologyPullback (ModuleCat.of ℚ ℚ) g s d
  let N := (p + r) + (q + s)
  have hf : singularCohomologyPullback (ModuleCat.of ℚ ℚ) f (p + r)
      (singularCohomologyCup X p r a c) = singularCohomologyCup Z p r u w :=
    Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback f p r a c
  have hg : singularCohomologyPullback (ModuleCat.of ℚ ℚ) g (q + s)
      (singularCohomologyCup Y q s b d) = singularCohomologyCup Z q s v t :=
    Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback g q s b d
  rw [externalCup_tmul, externalCup_tmul, externalCup_tmul, hf, hg]
  change castDegree Z (_ : (p + q) + (r + s) = N)
    (singularCohomologyCup Z (p + q) (r + s) (singularCohomologyCup Z p q u v)
      (singularCohomologyCup Z r s w t)) = _
  calc
    _ = castDegree Z (by omega : p + (q + (r + s)) = N)
        (singularCohomologyCup Z p (q + (r + s)) u
          (singularCohomologyCup Z q (r + s) v (singularCohomologyCup Z r s w t))) :=
      cast_cup_assoc Z _ _ u v (singularCohomologyCup Z r s w t)
    _ = castDegree Z (by omega : p + ((q + r) + s) = N)
        (singularCohomologyCup Z p ((q + r) + s) u
          (singularCohomologyCup Z (q + r) s (singularCohomologyCup Z q r v w) t)) := by
      rw [← cup_assoc_here Z v w t, cast_cup_right]
    _ = (-1 : ℚ) ^ (q * r) • castDegree Z (by omega : p + ((r + q) + s) = N)
        (singularCohomologyCup Z p ((r + q) + s) u
          (singularCohomologyCup Z (r + q) s (singularCohomologyCup Z r q w v) t)) := by
      rw [Products.CupGradedCommutativity.singularCohomologyCup_graded_comm Z v w]
      simp only [map_smul, LinearMap.smul_apply, cup_cast_left, cast_cup_right]
    _ = (-1 : ℚ) ^ (q * r) • castDegree Z (by omega : p + (r + (q + s)) = N)
        (singularCohomologyCup Z p (r + (q + s)) u
          (singularCohomologyCup Z r (q + s) w (singularCohomologyCup Z q s v t))) := by
      rw [← cup_assoc_here Z w v t, cast_cup_right]
    _ = _ := by
      apply congrArg ((-1 : ℚ) ^ (q * r) • ·)
      exact (cast_cup_assoc Z (Eq.refl N) _ u w (singularCohomologyCup Z q s v t)).symm

#print axioms cup_external_mul_external

end

end Mumford.ExternalCupKoszul
