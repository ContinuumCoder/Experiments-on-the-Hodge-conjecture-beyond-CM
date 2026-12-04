import MumfordUpstream.MumfordSquareProjectorCup
import MumfordUpstream.PairingCupGrouping

/-! Compatibility of the middle Künneth component with the split action
on the exterior cohomology of the abelian square. -/

namespace Mumford.MumfordSquare

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open Mumford.ExteriorSquare (HodgeOne CupComparison)
open Mumford.ExteriorTensor Mumford.GeometricCorrespondences
open Mumford.Betti (pullback)
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K]

section ExteriorJoin

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private def exteriorInclusion (f : V →ₗ[K] W) : (⋀[K]^2 V) →ₗ[K] ExteriorAlgebra K W :=
  (⋀[K]^2 W).subtype.comp (exteriorPower.map 2 f)

/-- The exterior product of two pairs, after applying a linear map to each pair. -/
private def exteriorJoin (f g : V →ₗ[K] W) :
    (⋀[K]^2 V) ⊗[K] (⋀[K]^2 V) →ₗ[K] (⋀[K]^4 W) :=
  TensorProduct.lift {
    toFun x := ((LinearMap.mulLeft K (exteriorInclusion f x)).comp (exteriorInclusion g)).codRestrict
      (⋀[K]^4 W) (fun y => SetLike.mul_mem_graded (exteriorPower.map 2 f x).property
        (exteriorPower.map 2 g y).property)
    map_add' x y := by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      change exteriorInclusion f (x + y) * exteriorInclusion g z = _
      simp only [map_add, add_mul]
      rfl
    map_smul' a x := by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      change exteriorInclusion f (a • x) * exteriorInclusion g z = _
      simp only [map_smul, smul_mul_assoc]
      rfl }

private theorem exteriorJoin_tmul_wedge (f g : V →ₗ[K] W) (u v : Fin 2 → V) :
    exteriorJoin f g (exteriorPower.ιMulti K 2 u ⊗ₜ[K] exteriorPower.ιMulti K 2 v) =
      exteriorPower.ιMulti K 4 (Fin.append (f ∘ u) (g ∘ v)) := by
  apply Subtype.ext
  change exteriorInclusion f (exteriorPower.ιMulti K 2 u) *
    exteriorInclusion g (exteriorPower.ιMulti K 2 v) = _
  simp only [LinearMap.comp_apply, exteriorInclusion,
    exteriorPower.map_apply_ιMulti, Submodule.subtype_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_mul_ιMulti]

private theorem exteriorJoin_naturality (f g : V →ₗ[K] W) (R : Module.End K V) (S : Module.End K W)
    (hf : ∀ x, S (f x) = f (R x)) (hg : ∀ x, S (g x) = g (R x)) :
    (exteriorPower.map 4 S).comp (exteriorJoin f g) =
      (exteriorJoin f g).comp (TensorProduct.map (exteriorPower.map 2 R) (exteriorPower.map 2 R)) := by
  let L := (exteriorPower.map 4 S).comp (exteriorJoin f g)
  let R' := (exteriorJoin f g).comp (TensorProduct.map (exteriorPower.map 2 R) (exteriorPower.map 2 R))
  apply TensorProduct.ext
  change TensorProduct.curry L = TensorProduct.curry R'
  refine exteriorPower.linearMap_ext (R := K) (n := 2) (M := V)
    (N := (⋀[K]^2 V) →ₗ[K] (⋀[K]^4 W)) (f := TensorProduct.curry L) (g := TensorProduct.curry R') ?_
  apply AlternatingMap.ext
  intro u
  simp only [LinearMap.compAlternatingMap_apply]
  refine exteriorPower.linearMap_ext (R := K) (n := 2) (M := V) (N := (⋀[K]^4 W))
    (f := TensorProduct.curry L (exteriorPower.ιMulti K 2 u))
    (g := TensorProduct.curry R' (exteriorPower.ιMulti K 2 u)) ?_
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, TensorProduct.curry_apply, L, R',
    LinearMap.comp_apply, TensorProduct.map_tmul, exteriorJoin_tmul_wedge, exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) i
  · simp only [Function.comp_apply, Fin.append_left, hf]
  · simp only [Function.comp_apply, Fin.append_right, hg]

end ExteriorJoin

variable (K) [Algebra ℚ K]

private abbrev f₁ (A : AbelianVariety) := (pullback (nativeProductFst A.variety A.variety) 1).baseChange K
private abbrev f₂ (A : AbelianVariety) := (pullback (nativeProductSnd A.variety A.variety) 1).baseChange K

private theorem scalarCup_on_rational_wedge {A : AbelianVariety} {H : HodgeOne A}
    (C : CupComparison A H) {ι : Type*} [LinearOrder ι]
    (b : Basis ι ℚ (A.variety.rationalCohomology 1)) (n : ℕ) (v : Fin n → A.variety.rationalCohomology 1) :
    abelianScalarExterior C n b (exteriorPower.ιMulti K n (fun i => (1 : K) ⊗ₜ[ℚ] v i)) =
      (1 : K) ⊗ₜ[ℚ] orderedDegreeOneCup A.variety n v := by
  rw [abelianScalarExterior, LinearEquiv.trans_apply, exteriorBaseChange_wedge,
    LinearEquiv.baseChange_tmul, C.wedge, orderedDegreeOneCup_abelian]

private theorem external22_on_rational_tensor (A : AbelianVariety)
    (x y : A.variety.rationalCohomology 2) :
    squareExternal22OverField K A (((1 : K) ⊗ₜ[ℚ] x) ⊗ₜ[K] ((1 : K) ⊗ₜ[ℚ] y)) =
      (1 : K) ⊗ₜ[ℚ] nativeExternalCup A.variety A.variety 2 2 (x ⊗ₜ[ℚ] y) := by
  simp only [squareExternal22OverField, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, one_mul, LinearMap.baseChange_tmul]
  rw [nativeSquareExternal22_eq_projectionCup]
  rfl

/-- Joining the two exterior pairs gives the actual Künneth inclusion
in degree four. The identity includes the normalization of the Betti cup. -/
private theorem squareExternal22_exteriorJoin (A : AbelianVariety) {H : HodgeOne A}
    {J : HodgeOne (abelianProduct A A)} (C : CupComparison A H) (C₄ : CupComparison (abelianProduct A A) J)
    {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (b : Basis ι ℚ (A.variety.rationalCohomology 1)) (d : Basis κ ℚ ((square A).rationalCohomology 1)) :
    (abelianScalarExterior (K := K) C₄ 4 d).toLinearMap.comp (exteriorJoin (f₁ K A) (f₂ K A)) =
      (squareExternal22OverField K A).comp
        (TensorProduct.map (abelianScalarExterior C 2 b).toLinearMap (abelianScalarExterior C 2 b).toLinearMap) := by
  let B := ((b.baseChange K).exteriorPower 2).tensorProduct ((b.baseChange K).exteriorPower 2)
  apply B.ext
  rintro ⟨i, j⟩
  let u (k : Fin 2) := b (Set.powersetCard.ofFinEmbEquiv.symm i k)
  let v (k : Fin 2) := b (Set.powersetCard.ofFinEmbEquiv.symm j k)
  let U (k : Fin 2) := (1 : K) ⊗ₜ[ℚ] u k
  let V (k : Fin 2) := (1 : K) ⊗ₜ[ℚ] v k
  have hb : B (i, j) = exteriorPower.ιMulti K 2 U ⊗ₜ[K] exteriorPower.ιMulti K 2 V := by
    simp only [B, Basis.tensorProduct_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      Basis.baseChange_apply, Function.comp_def, u, v, U, V]
  rw [hb]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, exteriorJoin_tmul_wedge,
    U, V, scalarCup_on_rational_wedge]
  rw [external22_on_rational_tensor]
  have hw : Fin.append (f₁ K A ∘ U) (f₂ K A ∘ V) =
      fun k => (1 : K) ⊗ₜ[ℚ] Fin.append (fun l => pullback (nativeProductFst A.variety A.variety) 1 (u l))
        (fun l => pullback (nativeProductSnd A.variety A.variety) 1 (v l)) k := by
    funext k
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · simp only [Fin.append_left, Function.comp_apply, U, LinearMap.baseChange_tmul]
    · simp only [Fin.append_right, Function.comp_apply, V, LinearMap.baseChange_tmul]
  refine (congrArg (fun t => abelianScalarExterior C₄ 4 d (exteriorPower.ιMulti K 4 t)) hw).trans ?_
  rw [scalarCup_on_rational_wedge]
  exact congrArg ((1 : K) ⊗ₜ[ℚ] ·) (nativeExternalCup_orderedDegreeOneCup A.variety A.variety 2 2 u v)

/-- The action induced by a pair of degree-one actions preserves the
actual bidegree `(2,2)` and acts there as the tensor of the exterior squares. -/
theorem squareExternal22_equivariant (A : AbelianVariety) {H : HodgeOne A}
    {J : HodgeOne (abelianProduct A A)} (C : CupComparison A H) (C₄ : CupComparison (abelianProduct A A) J)
    {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (b : Basis ι ℚ (A.variety.rationalCohomology 1)) (d : Basis κ ℚ ((square A).rationalCohomology 1))
    (R : Module.End K (extendedH1 K A)) (S : Module.End K (extendedH1 K (abelianProduct A A)))
    (hf : ∀ x, S (f₁ K A x) = f₁ K A (R x)) (hg : ∀ x, S (f₂ K A x) = f₂ K A (R x))
    (t : (⋀[K]^2 (extendedH1 K A)) ⊗[K] (⋀[K]^2 (extendedH1 K A))) :
    let T := (squareExternal22OverField K A).comp
      (TensorProduct.map (abelianScalarExterior C 2 b).toLinearMap (abelianScalarExterior C 2 b).toLinearMap)
    cohomologyAction C₄ 4 d S (T t) =
      T (TensorProduct.map (exteriorPower.map 2 R) (exteriorPower.map 2 R) t) := by
  dsimp only
  have hc := squareExternal22_exteriorJoin K A C C₄ b d
  rw [← hc]
  simp only [cohomologyAction, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply,
    LinearEquiv.symm_apply_apply]
  exact congrArg (abelianScalarExterior C₄ 4 d) (LinearMap.congr_fun (exteriorJoin_naturality _ _ R S hf hg) t)

#print axioms squareExternal22_equivariant

end

end Mumford.MumfordSquare
