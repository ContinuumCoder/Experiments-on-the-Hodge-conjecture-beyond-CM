import OAI.AlgebraicTopology.Kunneth.ComparisonLow
import OAI.AlgebraicTopology.Kunneth.CohomologyTensorNe

/-! # A natural degree-two transfer on singular chains of a product -/

namespace MumfordUpstream.CurveSlantChains

open CategoryTheory CategoryTheory.MonoidalCategory HomologicalComplex
open OAI.AlgebraicTopology.Kunneth.ProductModelsAs.Construction.ProductModels
open OAI.AlgebraicTopology.Kunneth.ComparisonLow.Construction.EilenbergZilber
open OAI.AlgebraicTopology.Kunneth.CohomologyTensorNe.Construction.TensorProjections
open AlgebraicTopology
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev chains (X : TopCat.{0}) := (scalarChains ℚ).obj X

variable {C X Y : TopCat.{0}} (z : (chains C).X 2)

/-- Cross a rational singular chain with a fixed two-chain of the
compact curve, using the native Eilenberg–Zilber map. -/
def crossTwo (X : TopCat.{0}) (n : ℕ) : (chains X).X n ⟶ (chains (TopCat.of (C × X))).X (2 + n) :=
  ModuleCat.ofHom (TensorProduct.mk ℚ ((chains C).X 2) ((chains X).X n) z) ≫
    ιTensorObj (chains C) (chains X) 2 n (2 + n) rfl ≫
    ((cross ℚ).f (2 + n)).app (C, X)

private theorem tensorClosedTwo (X : TopCat.{0}) (hz : (chains C).d 2 1 z = 0) (n : ℕ)
    (x : (chains X).X (n + 1)) :
    (chains C ⊗ chains X).d (2 + (n + 1)) (2 + n)
      (ιTensorObj (chains C) (chains X) 2 (n + 1) (2 + (n + 1)) rfl (z ⊗ₜ[ℚ] x)) =
    ιTensorObj (chains C) (chains X) 2 n (2 + n) rfl (z ⊗ₜ[ℚ] (chains X).d (n + 1) n x) := by
  let A := chains C
  let B := chains X
  let D := curriedTensor (ModuleCat.{0} ℚ)
  let sh := ComplexShape.down ℕ
  have h : 1 + (n + 1) = 2 + n := by omega
  have hd : ιMapBifunctor A B D sh 2 (n + 1) (2 + (n + 1)) rfl ≫
      (mapBifunctor A B D sh).d (2 + (n + 1)) (2 + n) =
    (A.d 2 1 ⊗ₘ 𝟙 (B.X (n + 1))) ≫ ιTensorObj A B 1 (n + 1) (2 + n) h +
      (𝟙 (A.X 2) ⊗ₘ B.d (n + 1) n) ≫ ιTensorObj A B 2 n (2 + n) rfl := by
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq A B _ _ (show sh.Rel 2 1 from rfl) (n + 1) (2 + n) h,
      mapBifunctor.d₂_eq A B _ _ 2 (show sh.Rel (n + 1) n from rfl) (2 + n) rfl]
    change (1 : ℤˣ) • ((A.d 2 1 ▷ B.X (n + 1)) ≫ ιTensorObj A B 1 (n + 1) (2 + n) h) +
      ((-1 : ℤˣ) ^ 2) • ((A.X 2 ◁ B.d (n + 1) n) ≫ ιTensorObj A B 2 n (2 + n) rfl) = _
    rw [one_smul, pow_two, neg_mul_neg, one_mul, one_smul, tensorHom_id, id_tensorHom]
  have he := ConcreteCategory.congr_hom hd (z ⊗ₜ[ℚ] x)
  change (A ⊗ B).d (2 + (n + 1)) (2 + n)
      (ιTensorObj A B 2 (n + 1) (2 + (n + 1)) rfl (z ⊗ₜ[ℚ] x)) =
    ιTensorObj A B 1 (n + 1) (2 + n) h (TensorProduct.map (A.d 2 1).hom LinearMap.id (z ⊗ₜ[ℚ] x)) +
      ιTensorObj A B 2 n (2 + n) rfl
        (TensorProduct.map LinearMap.id (B.d (n + 1) n).hom (z ⊗ₜ[ℚ] x)) at he
  have hz' : (A.d 2 1).hom z = 0 := hz
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, hz', TensorProduct.zero_tmul,
    map_zero, zero_add] using he

/-- The singular boundary commutes with crossing by a two-cycle.
The shift is even, so the comparison carries a positive sign. -/
theorem crossTwo_boundary (X : TopCat.{0}) (hz : (chains C).d 2 1 z = 0) (n : ℕ) :
    crossTwo z X (n + 1) ≫ (chains (TopCat.of (C × X))).d (2 + (n + 1)) (2 + n) =
      (chains X).d (n + 1) n ≫ crossTwo z X n := by
  let f := (cross ℚ)
  let p := (C, X)
  have H := NatTrans.congr_app (f.comm (2 + (n + 1)) (2 + n)) p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (chains (TopCat.of (C × X))).d (2 + (n + 1)) (2 + n)
    ((f.f (2 + (n + 1))).app p
      (ιTensorObj (chains C) (chains X) 2 (n + 1) (2 + (n + 1)) rfl (z ⊗ₜ[ℚ] a))) =
    (f.f (2 + n)).app p
      (ιTensorObj (chains C) (chains X) 2 n (2 + n) rfl (z ⊗ₜ[ℚ] ((chains X).d (n + 1) n a)))
  let v := ιTensorObj (chains C) (chains X) 2 (n + 1) (2 + (n + 1)) rfl (z ⊗ₜ[ℚ] a)
  have h := ConcreteCategory.congr_hom H v
  change (chains (TopCat.of (C × X))).d (2 + (n + 1)) (2 + n)
      ((f.f (2 + (n + 1))).app p v) =
    (f.f (2 + n)).app p ((chains C ⊗ chains X).d (2 + (n + 1)) (2 + n) v) at h
  rw [h]
  exact congrArg ((f.f (2 + n)).app p) (tensorClosedTwo z X hz n a)

/-- In degree zero the crossed chain is closed, so the same shifted
comparison also commutes across its lowest nonzero target term. -/
theorem crossTwo_boundary_zero (X : TopCat.{0}) (hz : (chains C).d 2 1 z = 0) :
    crossTwo z X 0 ≫ (chains (TopCat.of (C × X))).d 2 1 = 0 := by
  let A := chains C
  let B := chains X
  let D := curriedTensor (ModuleCat.{0} ℚ)
  let sh := ComplexShape.down ℕ
  have hd : ιMapBifunctor A B D sh 2 0 2 rfl ≫ (mapBifunctor A B D sh).d 2 1 =
      (A.d 2 1 ⊗ₘ 𝟙 (B.X 0)) ≫ ιTensorObj A B 1 0 1 rfl := by
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq A B _ _ (show sh.Rel 2 1 from rfl) 0 1 rfl,
      mapBifunctor.d₂_eq_zero A B _ _ 2 0 1 (by simp), add_zero]
    change (1 : ℤˣ) • ((A.d 2 1 ▷ B.X 0) ≫ ιTensorObj A B 1 0 1 rfl) = _
    rw [one_smul, tensorHom_id]
  let f := cross ℚ
  let p : SpacePair := (C, X)
  have H := NatTrans.congr_app (f.comm 2 1) p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let v := ιTensorObj A B 2 0 2 rfl (z ⊗ₜ[ℚ] a)
  have hv := ConcreteCategory.congr_hom hd (z ⊗ₜ[ℚ] a)
  change (A ⊗ B).d 2 1 v =
    ιTensorObj A B 1 0 1 rfl (TensorProduct.map (A.d 2 1).hom LinearMap.id (z ⊗ₜ[ℚ] a)) at hv
  have hz' : (A.d 2 1).hom z = 0 := hz
  have hv' : (A ⊗ B).d 2 1 v = 0 := by
    simpa only [TensorProduct.map_tmul, LinearMap.id_apply, hz', TensorProduct.zero_tmul, map_zero] using hv
  have h := ConcreteCategory.congr_hom H v
  change (chains (TopCat.of (C × X))).d 2 1 ((f.f 2).app p v) = (f.f 1).app p ((A ⊗ B).d 2 1 v) at h
  change (chains (TopCat.of (C × X))).d 2 1 ((f.f 2).app p v) = 0
  rw [h, hv', map_zero]

/-- The crossing map commutes with all maps of the base, in particular all
recovery maps on the open-set singular cochain presheaf. -/
theorem crossTwo_natural (u : X ⟶ Y) (n : ℕ) :
    ((scalarChains ℚ).map u).f n ≫ crossTwo z Y n =
      crossTwo z X n ≫ ((scalarChains ℚ).map
        (productSpace.map ((𝟙 C, u) : (C, X) ⟶ (C, Y)))).f (2 + n) := by
  let a : (C, X) ⟶ (C, Y) := (𝟙 C, u)
  let F := (cross ℚ).f (2 + n)
  let b := (scalarChains ℚ).map u
  have h : ιTensorObj (chains C) (chains X) 2 n (2 + n) rfl ≫
      (HomologicalComplex.tensorHom (𝟙 (chains C)) b).f (2 + n) =
    (𝟙 ((chains C).X 2) ⊗ₘ b.f n) ≫ ιTensorObj (chains C) (chains Y) 2 n (2 + n) rfl :=
    inclusion_tensorHom (chains C) (chains X) (𝟙 (chains C)) b (2 + n) ⟨(2, n), rfl⟩
  have H : (HomologicalComplex.tensorHom (𝟙 (chains C)) b).f (2 + n) ≫ F.app (C, Y) =
      F.app (C, X) ≫ ((scalarChains ℚ).map (productSpace.map a)).f (2 + n) := by
    have he := F.naturality a
    have ha : (scalarChains ℚ).map (𝟙 C) = 𝟙 (chains C) := CategoryTheory.Functor.map_id _ _
    change (HomologicalComplex.tensorHom ((scalarChains ℚ).map (𝟙 C)) b).f (2 + n) ≫ F.app (C, Y) = _ at he
    rwa [ha] at he
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let m := (HomologicalComplex.tensorHom (𝟙 (chains C)) b).f (2 + n)
  let g := ((scalarChains ℚ).map (productSpace.map a)).f (2 + n)
  let t := ιTensorObj (chains C) (chains X) 2 n (2 + n) rfl (z ⊗ₜ[ℚ] x)
  change F.app (C, Y) (ιTensorObj (chains C) (chains Y) 2 n (2 + n) rfl (z ⊗ₜ[ℚ] b.f n x)) =
    g (F.app (C, X) t)
  have hH : F.app (C, Y) (m t) = g (F.app (C, X) t) := ConcreteCategory.congr_hom H t
  have hv := ConcreteCategory.congr_hom h (z ⊗ₜ[ℚ] x)
  change m t = ιTensorObj (chains C) (chains Y) 2 n (2 + n) rfl
    (TensorProduct.map LinearMap.id (b.f n).hom (z ⊗ₜ[ℚ] x)) at hv
  rw [← hH, hv, TensorProduct.map_tmul, LinearMap.id_apply]

#print axioms crossTwo_boundary
#print axioms crossTwo_boundary_zero
#print axioms crossTwo_natural

end

end MumfordUpstream.CurveSlantChains
