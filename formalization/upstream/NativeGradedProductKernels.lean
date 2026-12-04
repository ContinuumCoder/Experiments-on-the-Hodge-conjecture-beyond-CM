import MumfordUpstream.GradedGeometricCorrespondences
import MumfordUpstream.NativeProjectiveProductCycles
import MumfordUpstream.BettiProductPushforward

/-! # Normalized exterior products of graded algebraic cycle kernels -/

namespace Mumford.GeometricCorrespondences

open CategoryTheory CategoryTheory.Limits OAI.AlgebraicGeometry OAI.AlgebraicTopology
open CartesianMonoidalCategory
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Products.CupCohomology Products.CupCohomologyAlgebra
open Mumford.Betti Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The rational action of a genuine cycle kernel in an arbitrary Betti degree. -/
def rationalGradedCycleAction {X Y P : Variety} (f : P.toOver ⟶ X.toOver) (g : P.toOver ⟶ Y.toOver)
    (c p q n : ℕ) (hP : ((c + c) + p) + n = 2 * P.complexDimension)
    (hY : q + n = 2 * Y.complexDimension) (z : RationalDimensionCycle P c) :
    X.rationalCohomology p →ₗ[ℚ] Y.rationalCohomology q :=
  (pushforward g ((c + c) + p) q n hP hY).comp
    ((singularCohomologyCup (TopCat.of P.analyticSpace) (c + c) p (P.rationalCycleClass c z)).comp
      (pullback f p))

/-- The splitting-field action of a rational kernel is base change of its
actual rational action. -/
theorem gradedCycleAction_of_rational {X Y P : Variety} (K : Type*) [Field K] [Algebra ℚ K]
    (f : P.toOver ⟶ X.toOver) (g : P.toOver ⟶ Y.toOver) (c p q n : ℕ)
    (hP : ((c + c) + p) + n = 2 * P.complexDimension) (hY : q + n = 2 * Y.complexDimension)
    (z : RationalDimensionCycle P c) :
    gradedCycleAction K f g c p q n hP hY ((1 : K) ⊗ₜ[ℚ] z) =
      (rationalGradedCycleAction f g c p q n hP hY z).baseChange K := by
  apply LinearMap.ext
  intro a
  induction a using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul k a =>
    simp only [gradedCycleAction, rationalGradedCycleAction, LinearMap.comp_apply, LinearMap.baseChange_tmul,
      MixedKunnethCoefficientCup.coefficientBettiCup_tmul, one_mul]
    rfl

/-- Rescaling a rational cycle rescales its graded Betti action. -/
theorem rationalGradedCycleAction_smul {X Y P : Variety} (f : P.toOver ⟶ X.toOver)
    (g : P.toOver ⟶ Y.toOver) (c p q n : ℕ) (hP : ((c + c) + p) + n = 2 * P.complexDimension)
    (hY : q + n = 2 * Y.complexDimension) (z : RationalDimensionCycle P c) (s : ℚ)
    (a : X.rationalCohomology p) :
    rationalGradedCycleAction f g c p q n hP hY (s • z) a =
      s • rationalGradedCycleAction f g c p q n hP hY z a := by
  change pushforward g ((c + c) + p) q n hP hY
    (singularCohomologyCup (TopCat.of P.analyticSpace) (c + c) p (P.rationalCycleClass c (s • z)) (pullback f p a)) =
    s • pushforward g ((c + c) + p) q n hP hY
      (singularCohomologyCup (TopCat.of P.analyticSpace) (c + c) p (P.rationalCycleClass c z) (pullback f p a))
  rw [map_smul, map_smul, LinearMap.smul_apply, map_smul]

/-- Exterior cup on the chosen native projective product. -/
abbrev nativeExternalCup (X Y : Variety) (p q : ℕ) :
    X.rationalCohomology p ⊗[ℚ] Y.rationalCohomology q →ₗ[ℚ] (nativeProduct X Y).rationalCohomology (p + q) :=
  externalCup (pointsMap (nativeProductFst X Y)) (pointsMap (nativeProductSnd X Y)) p q

private abbrev castDegree (P : Variety) {a b : ℕ} (h : a = b) :=
  cohomologyCast (TopCat.toSSet.obj (TopCat.of P.analyticSpace)) (ModuleCat.of ℚ ℚ) h

private theorem cast_cup_degreeCast {P : Variety} {d d' n r : ℕ} (h : d = d')
    (h₁ : d + n = r) (h₂ : d' + n = r) (x : P.rationalCohomology d) (y : P.rationalCohomology n) :
    castDegree P h₂ (singularCohomologyCup (TopCat.of P.analyticSpace) d' n (degreeCast P h x) y) =
      castDegree P h₁ (singularCohomologyCup (TopCat.of P.analyticSpace) d n x y) := by
  cases h
  rfl

private theorem pushforward_cast_source {P Y : Variety} (f : P.toOver ⟶ Y.toOver) {d d' r n : ℕ}
    (h : d = d') (hP : d + n = 2 * P.complexDimension) (hP' : d' + n = 2 * P.complexDimension)
    (hY : r + n = 2 * Y.complexDimension) (a : P.rationalCohomology d) :
    pushforward f d' r n hP' hY (castDegree P h a) = pushforward f d r n hP hY a := by
  cases h
  rfl

private theorem cycle_class_cup_external {P₁ P₂ : Variety} (c d p q : ℕ)
    (z : RationalDimensionCycle P₁ c) (w : RationalDimensionCycle P₂ d)
    (a : P₁.rationalCohomology p) (b : P₂.rationalCohomology q) :
    let P := nativeProduct P₁ P₂
    let zw := nativeExteriorCycle (nativeProductFst P₁ P₂) (nativeProductSnd P₁ P₂)
      (nativeProductLimit P₁ P₂) c d z w
    castDegree P (by omega : ((c + d) + (c + d)) + (p + q) = ((c + c) + p) + ((d + d) + q))
      (singularCohomologyCup (TopCat.of P.analyticSpace) ((c + d) + (c + d)) (p + q)
        (P.rationalCycleClass (c + d) zw) (nativeExternalCup P₁ P₂ p q (a ⊗ₜ[ℚ] b))) =
    nativeExternalCup P₁ P₂ ((c + c) + p) ((d + d) + q)
      (singularCohomologyCup (TopCat.of P₁.analyticSpace) (c + c) p (P₁.rationalCycleClass c z) a ⊗ₜ[ℚ]
        singularCohomologyCup (TopCat.of P₂.analyticSpace) (d + d) q (P₂.rationalCycleClass d w) b) := by
  dsimp only
  rw [nativeExteriorCycle_class, cast_cup_degreeCast]
  have h := cup_external_mul_external (pointsMap (nativeProductFst P₁ P₂))
    (pointsMap (nativeProductSnd P₁ P₂)) (c + c) (d + d) p q
    (P₁.rationalCycleClass c z) (P₂.rationalCycleClass d w) a b
  have he : (-1 : ℚ) ^ ((d + d) * p) = 1 := by
    rw [Nat.add_mul, neg_one_pow_eq_pow_mod_two]
    have hx : (d * p + d * p) % 2 = 0 := by omega
    rw [hx, pow_zero]
  rw [he, one_smul] at h
  exact h

namespace Correspondence

variable {X₁ X₂ Y₁ Y₂ : Variety} {p₁ p₂ q₁ q₂ : ℕ}

/-- The source projection for the exterior product of two actual kernels. -/
def productFirst (F : Correspondence X₁ Y₁ p₁ q₁) (G : Correspondence X₂ Y₂ p₂ q₂) :
    (nativeProduct F.product G.product).toOver ⟶ (nativeProduct X₁ X₂).toOver :=
  lift (nativeProductFst F.product G.product ≫ F.first) (nativeProductSnd F.product G.product ≫ G.first)

/-- The target projection for the exterior product of two actual kernels. -/
def productSecond (F : Correspondence X₁ Y₁ p₁ q₁) (G : Correspondence X₂ Y₂ p₂ q₂) :
    (nativeProduct F.product G.product).toOver ⟶ (nativeProduct Y₁ Y₂).toOver :=
  lift (nativeProductFst F.product G.product ≫ F.second) (nativeProductSnd F.product G.product ≫ G.second)

/-- The genuine exterior product cycle can be rescaled rationally so that
its arbitrary-degree action on a pure exterior class is exactly the two
given kernel actions. A single rescaling works in every degree. -/
theorem exists_normalized_exterior_cycle_action [PathConnectedSpace X₁.analyticSpace]
    [PathConnectedSpace X₂.analyticSpace] [PathConnectedSpace Y₁.analyticSpace] [PathConnectedSpace Y₂.analyticSpace]
    (F : Correspondence X₁ Y₁ p₁ q₁) (G : Correspondence X₂ Y₂ p₂ q₂)
    (z : RationalDimensionCycle F.product F.codimension) (w : RationalDimensionCycle G.product G.codimension) :
    let P := nativeProduct F.product G.product
    let Y := nativeProduct Y₁ Y₂
    let c := F.codimension
    let d := G.codimension
    ∃ u : RationalDimensionCycle P (c + d),
    ∀ (p q r s m n : ℕ) (h₁ : ((c + c) + p) + m = 2 * F.product.complexDimension)
      (h₂ : ((d + d) + q) + n = 2 * G.product.complexDimension)
      (h₃ : r + m = 2 * Y₁.complexDimension) (h₄ : s + n = 2 * Y₂.complexDimension)
      (a : X₁.rationalCohomology p) (b : X₂.rationalCohomology q),
    rationalGradedCycleAction (productFirst F G) (productSecond F G) (c + d) (p + q) (r + s) (m + n)
      (by have hP := nativeProduct_dim F.product G.product; omega)
      (by have hY := nativeProduct_dim Y₁ Y₂; omega) u
      (nativeExternalCup X₁ X₂ p q (a ⊗ₜ[ℚ] b)) =
    nativeExternalCup Y₁ Y₂ r s
      (rationalGradedCycleAction F.first F.second c p r m h₁ h₃ z a ⊗ₜ[ℚ]
        rationalGradedCycleAction G.first G.second d q s n h₂ h₄ w b) := by
  dsimp only
  let P := nativeProduct F.product G.product
  let Y := nativeProduct Y₁ Y₂
  let c := F.codimension
  let d := G.codimension
  let π₁ := nativeProductFst F.product G.product
  let π₂ := nativeProductSnd F.product G.product
  let : PathConnectedSpace F.product.analyticSpace := projectiveProduct_pathConnected F.first F.second F.isProduct
  let : PathConnectedSpace G.product.analyticSpace := projectiveProduct_pathConnected G.first G.second G.isProduct
  let : PathConnectedSpace P.analyticSpace := projectiveProduct_pathConnected π₁ π₂ (nativeProductLimit _ _)
  let : PathConnectedSpace Y.analyticSpace := projectiveProduct_pathConnected
    (nativeProductFst Y₁ Y₂) (nativeProductSnd Y₁ Y₂) (nativeProductLimit _ _)
  obtain ⟨κ, hκ, hpush⟩ := exists_product_pushforward_factor π₁ π₂ (nativeProductFst Y₁ Y₂) (nativeProductSnd Y₁ Y₂)
    (nativeProductPointIso F.product G.product) (nativeProductPointIso Y₁ Y₂)
    (nativeProductPointIso_fst F.product G.product) (nativeProductPointIso_snd F.product G.product)
    (nativeProductPointIso_fst Y₁ Y₂) (nativeProductPointIso_snd Y₁ Y₂)
    (nativeProduct_dim F.product G.product) (nativeProduct_dim Y₁ Y₂)
  let u := nativeExteriorCycle π₁ π₂ (nativeProductLimit F.product G.product) c d z w
  refine ⟨κ⁻¹ • u, ?_⟩
  intro p q r s m n h₁ h₂ h₃ h₄ a b
  rw [rationalGradedCycleAction_smul]
  suffices hact : rationalGradedCycleAction (productFirst F G) (productSecond F G) (c + d) (p + q) (r + s) (m + n)
      (by have hP := nativeProduct_dim F.product G.product; omega)
      (by have hY := nativeProduct_dim Y₁ Y₂; omega) u
      (nativeExternalCup X₁ X₂ p q (a ⊗ₜ[ℚ] b)) =
    κ • nativeExternalCup Y₁ Y₂ r s
      (rationalGradedCycleAction F.first F.second c p r m h₁ h₃ z a ⊗ₜ[ℚ]
        rationalGradedCycleAction G.first G.second d q s n h₂ h₄ w b) by
    rw [hact, inv_smul_smul₀ hκ]
  let D := ((c + d) + (c + d)) + (p + q)
  let D' := ((c + c) + p) + ((d + d) + q)
  have hD : D = D' := by omega
  have hP0 : P.complexDimension = F.product.complexDimension + G.product.complexDimension :=
    nativeProduct_dim F.product G.product
  have hY0 : Y.complexDimension = Y₁.complexDimension + Y₂.complexDimension := nativeProduct_dim Y₁ Y₂
  have hP₁ : D + (m + n) = 2 * P.complexDimension := by omega
  have hP₂ : D' + (m + n) = 2 * P.complexDimension := by omega
  have hY : (r + s) + (m + n) = 2 * Y.complexDimension := by omega
  let U := P.rationalCycleClass (c + d) u
  let a₀ := pullback F.first p a
  let b₀ := pullback G.first q b
  have hp := pullback_externalCup_distributes π₁ π₂ (nativeProductFst X₁ X₂) (nativeProductSnd X₁ X₂)
    F.first G.first (productFirst F G) (by simp [productFirst, π₁]) (by simp [productFirst, π₂]) p q a b
  change pullback (productFirst F G) (p + q) (nativeExternalCup X₁ X₂ p q (a ⊗ₜ[ℚ] b)) =
    nativeExternalCup F.product G.product p q (a₀ ⊗ₜ[ℚ] b₀) at hp
  change pushforward (productSecond F G) D (r + s) (m + n) hP₁ hY
    (singularCohomologyCup (TopCat.of P.analyticSpace) ((c + d) + (c + d)) (p + q) U
      (pullback (productFirst F G) (p + q) (nativeExternalCup X₁ X₂ p q (a ⊗ₜ[ℚ] b)))) = _
  rw [hp]
  let v := singularCohomologyCup (TopCat.of P.analyticSpace) ((c + d) + (c + d)) (p + q) U
    (nativeExternalCup F.product G.product p q (a₀ ⊗ₜ[ℚ] b₀))
  have hc := cycle_class_cup_external c d p q z w a₀ b₀
  change castDegree P hD v = _ at hc
  calc
    _ = pushforward (productSecond F G) D' (r + s) (m + n) hP₂ hY (castDegree P hD v) :=
      (pushforward_cast_source (productSecond F G) hD hP₁ hP₂ hY v).symm
    _ = _ := by
      rw [hc]
      exact hpush F.second G.second (productSecond F G) (by simp [productSecond, π₁]) (by simp [productSecond, π₂])
        _ _ r s m n h₁ h₂ h₃ h₄ _ _

end Correspondence

#print axioms gradedCycleAction_of_rational
#print axioms Correspondence.exists_normalized_exterior_cycle_action

end

end Mumford.GeometricCorrespondences
