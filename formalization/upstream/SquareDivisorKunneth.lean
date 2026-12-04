import MumfordUpstream.ExternalKunneth

/-! # Künneth components of products of two pullbacks and a mixed class -/

namespace Mumford.SquareDivisorKunneth

open CategoryTheory OAI.AlgebraicTopology Mumford.ExternalCupKoszul
open Products.CupCohomology Products.CupCohomologyAlgebra
open Cohomology.Singular.Functor
open Kunneth.CanonicalCohomology.Construction.CanonicalCohomologyKunneth
open scoped TensorProduct

noncomputable section

private abbrev pb {X Z : TopCat.{0}} (f : Z ⟶ X) (p : ℕ) : Betti X p →ₗ[ℚ] Betti Z p :=
  (singularCohomologyPullback (ModuleCat.of ℚ ℚ) f p).hom

private theorem pullback_unit {X Z : TopCat.{0}} (f : Z ⟶ X) :
    pb f 0 (singularCohomologyCupUnit X) = singularCohomologyCupUnit Z := by
  change singularCohomologyPullback (ModuleCat.of ℚ ℚ) f 0
    (Cohomology.Singular.Representatives.singularClass _ X 0
      (cocycleCupUnit (TopCat.toSSet.obj X))) = _
  rw [Cohomology.Singular.RepresentativesNaturality.singularCohomologyPullback_class]
  apply congrArg (Cohomology.Singular.Representatives.singularClass
    (ModuleCat.of ℚ ℚ) Z 0)
  apply Subtype.ext
  exact Products.Cup.cupUnit_pullback (TopCat.toSSet.map f)

private theorem external_left {X Y Z : TopCat.{0}} (f : Z ⟶ X) (g : Z ⟶ Y)
    (p : ℕ) (a : Betti X p) :
    externalCup f g p 0 (a ⊗ₜ[ℚ] singularCohomologyCupUnit Y) = pb f p a := by
  rw [externalCup_tmul]
  change singularCohomologyCup Z p 0 (pb f p a) (pb g 0 (singularCohomologyCupUnit Y)) = _
  rw [pullback_unit]
  exact cohomologyCup_cupUnit (TopCat.toSSet.obj Z) (pb f p a)

private theorem external_right_four {X Y Z : TopCat.{0}} (f : Z ⟶ X) (g : Z ⟶ Y)
    (a : Betti Y 4) :
    externalCup f g 0 4 (singularCohomologyCupUnit X ⊗ₜ[ℚ] a) = pb g 4 a := by
  rw [externalCup_tmul]
  change singularCohomologyCup Z 0 4 (pb f 0 (singularCohomologyCupUnit X)) (pb g 4 a) = _
  rw [pullback_unit]
  exact cohomologyCupUnit_cup (TopCat.toSSet.obj Z) (pb g 4 a)

private theorem cup_natural {X Z : TopCat.{0}} (f : Z ⟶ X)
    (p q : ℕ) (a : Betti X p) (b : Betti X q) :
    pb f (p + q) (singularCohomologyCup X p q a b) =
      singularCohomologyCup Z p q (pb f p a) (pb f q b) :=
  Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback f p q a b

private theorem cup_of_left_and_mixed {X Y Z : TopCat.{0}} (f : Z ⟶ X) (g : Z ⟶ Y)
    (a : Betti X 2) (b : Betti X 1) (c : Betti Y 1) :
    singularCohomologyCup Z 2 2 (pb f 2 a) (externalCup f g 1 1 (b ⊗ₜ[ℚ] c)) =
      externalCup f g 3 1 (singularCohomologyCup X 2 1 a b ⊗ₜ[ℚ] c) := by
  simp only [externalCup_tmul]
  change singularCohomologyCup Z 2 2 (pb f 2 a)
    (singularCohomologyCup Z 1 1 (pb f 1 b) (pb g 1 c)) =
      singularCohomologyCup Z 3 1 (pb f 3 (singularCohomologyCup X 2 1 a b)) (pb g 1 c)
  rw [cup_natural f 2 1 a b]
  exact (cohomologyCup_assoc (TopCat.toSSet.obj Z) (pb f 2 a) (pb f 1 b) (pb g 1 c)).symm

private theorem cup_of_mixed_and_right {X Y Z : TopCat.{0}} (f : Z ⟶ X) (g : Z ⟶ Y)
    (a : Betti X 1) (b : Betti Y 1) (c : Betti Y 2) :
    singularCohomologyCup Z 2 2 (externalCup f g 1 1 (a ⊗ₜ[ℚ] b)) (pb g 2 c) =
      externalCup f g 1 3 (a ⊗ₜ[ℚ] singularCohomologyCup Y 1 2 b c) := by
  simp only [externalCup_tmul]
  change singularCohomologyCup Z 2 2
    (singularCohomologyCup Z 1 1 (pb f 1 a) (pb g 1 b)) (pb g 2 c) =
      singularCohomologyCup Z 1 3 (pb f 1 a) (pb g 3 (singularCohomologyCup Y 1 2 b c))
  rw [cup_natural g 1 2 b c]
  exact cohomologyCup_assoc (TopCat.toSSet.obj Z) (pb f 1 a) (pb g 1 b) (pb g 2 c)

variable (X Y : TopCat.{0})
  [∀ n, FiniteDimensional ℚ ((Cohomology.Singular.Evaluation.singularScalarChains (R := ℚ) X).homology n)]
  [∀ n, FiniteDimensional ℚ ((Cohomology.Singular.Evaluation.singularScalarChains (R := ℚ) Y).homology n)]

private abbrev Z := TopCat.of (X × Y)
private abbrev f : Z X Y ⟶ X := TopCat.prodFst
private abbrev g : Z X Y ⟶ Y := TopCat.prodSnd
private abbrev proj := ExternalKunneth.projection X Y 2 2

private theorem external_right_two (a : Betti Y 2) :
    externalCup (f X Y) (g X Y) 0 2 (singularCohomologyCupUnit X ⊗ₜ[ℚ] a) = pb (g X Y) 2 a := by
  rw [externalCup_tmul]
  change singularCohomologyCup (Z X Y) 0 2 (pb (f X Y) 0 (singularCohomologyCupUnit X)) (pb (g X Y) 2 a) = _
  rw [pullback_unit]
  exact cohomologyCupUnit_cup (TopCat.toSSet.obj (Z X Y)) (pb (g X Y) 2 a)

private theorem tensor_ne_zero {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] {a : V} {b : W} (ha : a ≠ 0) (hb : b ≠ 0) : a ⊗ₜ[ℚ] b ≠ 0 := by
  let u : ℚ →ₗ[ℚ] W := LinearMap.toSpanSingleton ℚ W b
  have hu : u.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun x hx => by
    change x • b = 0 at hx
    exact (smul_eq_zero.mp hx).resolve_right hb
  obtain ⟨v, hv⟩ := u.exists_leftInverse_of_injective hu
  have hval : v b = 1 := by
    simpa [u] using LinearMap.congr_fun hv (1 : ℚ)
  intro h
  have h0 := congrArg ((TensorProduct.rid ℚ V).toLinearMap ∘ₗ TensorProduct.map LinearMap.id v) h
  exact ha (by simpa [hval] using h0)

private theorem unit_ne_zero (T : TopCat.{0}) {a : Betti T 2} (ha : a ≠ 0) :
    (singularCohomologyCupUnit (R := ℚ) T) ≠ 0 := by
  intro h
  have hu := cohomologyCup_cupUnit (TopCat.toSSet.obj T) (p := 2) a
  change singularCohomologyCup T 2 0 a (singularCohomologyCupUnit T) = a at hu
  rw [h, map_zero] at hu
  exact ha hu.symm

set_option maxHeartbeats 900000 in
/-- The two axis pullbacks and the external product of a nonzero mixed
tensor belong to different Künneth summands of degree two. -/
theorem linearIndependent_axis_mixed_axis (a : Betti X 2) (b : Betti Y 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (m : Betti X 1 ⊗[ℚ] Betti Y 1) (hm : m ≠ 0) :
    LinearIndependent ℚ (![pb (f X Y) 2 a, externalCup (f X Y) (g X Y) 1 1 m, pb (g X Y) 2 b] :
      Fin 3 → Betti (Z X Y) 2) := by
  let I := Kunneth.TensorHomologyD.Construction.TensorHomology.DegreePairs 2
  let i (j : Fin 3) : I := ⟨(2 - j.val, j.val), by have hj := j.isLt; omega⟩
  have hi : Function.Injective i := by
    intro j k h
    exact Fin.ext (congrArg (fun u : I => u.val.2) h)
  let V (u : I) := Betti X u.val.1 ⊗[ℚ] Betti Y u.val.2
  let v (j : Fin 3) : V (i j) := by
    refine Fin.cases (motive := fun j => V (i j)) (a ⊗ₜ[ℚ] singularCohomologyCupUnit Y) ?_ j
    intro j
    refine Fin.cases (motive := fun j => V (i j.succ)) m ?_ j
    intro j
    refine Fin.cases (motive := fun j => V (i j.succ.succ)) (singularCohomologyCupUnit X ⊗ₜ[ℚ] b) ?_ j
    intro j
    exact Fin.elim0 j
  have hv : ∀ j, v j ≠ 0 := by
    intro j
    fin_cases j
    · exact tensor_ne_zero ha (unit_ne_zero Y hb)
    · exact hm
    · exact tensor_ne_zero (unit_ne_zero X ha) hb
  have h := ExternalKunneth.linearIndependent_distinct_components X Y 2 i hi v hv
  let E := canonicalCohomologyEquiv (k := ℚ) X Y 2
  have he : (fun j => E (DirectSum.lof ℚ I V (i j) (v j))) =
      (![pb (f X Y) 2 a, externalCup (f X Y) (g X Y) 1 1 m, pb (g X Y) 2 b] : Fin 3 → Betti (Z X Y) 2) := by
    funext j
    fin_cases j
    · exact (ExternalKunneth.externalCup_eq_kunneth_inclusion X Y 2 0
        (a ⊗ₜ[ℚ] singularCohomologyCupUnit Y)).symm.trans (external_left (f X Y) (g X Y) 2 a)
    · exact (ExternalKunneth.externalCup_eq_kunneth_inclusion X Y 1 1 m).symm
    · exact (ExternalKunneth.externalCup_eq_kunneth_inclusion X Y 0 2
        (singularCohomologyCupUnit X ⊗ₜ[ℚ] b)).symm.trans (external_right_two X Y b)
  rw [← he]
  exact h

theorem projection22_two_left (a b : Betti X 2) :
    proj X Y (singularCohomologyCup (Z X Y) 2 2 (pb (f X Y) 2 a) (pb (f X Y) 2 b)) = 0 := by
  rw [← cup_natural, ← external_left (f X Y) (g X Y)]
  exact ExternalKunneth.projection22_externalCup40 X Y _

theorem projection22_two_right (a b : Betti Y 2) :
    proj X Y (singularCohomologyCup (Z X Y) 2 2 (pb (g X Y) 2 a) (pb (g X Y) 2 b)) = 0 := by
  rw [← cup_natural, ← external_right_four (f X Y) (g X Y)]
  exact ExternalKunneth.projection22_externalCup04 X Y _

theorem projection22_left_right (a : Betti X 2) (b : Betti Y 2) :
    proj X Y (singularCohomologyCup (Z X Y) 2 2 (pb (f X Y) 2 a) (pb (g X Y) 2 b)) = a ⊗ₜ[ℚ] b :=
  ExternalKunneth.projection_externalCup X Y 2 2 (a ⊗ₜ[ℚ] b)

theorem projection22_left_mixed (a : Betti X 2) (z : Betti X 1 ⊗[ℚ] Betti Y 1) :
    proj X Y (singularCohomologyCup (Z X Y) 2 2 (pb (f X Y) 2 a)
      (externalCup (f X Y) (g X Y) 1 1 z)) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul b c =>
    rw [cup_of_left_and_mixed]
    exact ExternalKunneth.projection22_externalCup31 X Y _
  | add u v hu hv => simp [map_add, hu, hv]

theorem projection22_mixed_right (c : Betti Y 2) (z : Betti X 1 ⊗[ℚ] Betti Y 1) :
    proj X Y (singularCohomologyCup (Z X Y) 2 2 (externalCup (f X Y) (g X Y) 1 1 z)
      (pb (g X Y) 2 c)) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [cup_of_mixed_and_right]
    exact ExternalKunneth.projection22_externalCup13 X Y _
  | add u v hu hv => simp [map_add, LinearMap.add_apply, hu, hv]

#print axioms projection22_two_left
#print axioms linearIndependent_axis_mixed_axis
#print axioms projection22_two_right
#print axioms projection22_left_right
#print axioms projection22_left_mixed
#print axioms projection22_mixed_right

end

end Mumford.SquareDivisorKunneth
