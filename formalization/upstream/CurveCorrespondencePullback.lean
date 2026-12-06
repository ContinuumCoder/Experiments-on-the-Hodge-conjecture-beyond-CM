import MumfordUpstream.CurveCorrespondenceProperPush
import MumfordUpstream.BettiProductPushforward
import MumfordUpstream.ProjectiveAnalyticConnected
import MumfordUpstream.CurveRetraction

/-! The pullback leg of a proper graph transports an actual curve
correction by pulling its cycle back on the product with the curve. -/

namespace Mumford.Betti

open CategoryTheory CartesianMonoidalCategory
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Products.CupCohomology Products.CupCohomologyAlgebra
open Mumford.GeometricCorrespondences Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private abbrev V := Mumford.Betti.Variety
private abbrev cup (X : V) (a b : ℕ) :=
  singularCohomologyCup (R := ℚ) (TopCat.of X.analyticSpace) a b
private abbrev unit (X : V) :=
  singularCohomologyCupUnit (R := ℚ) (TopCat.of X.analyticSpace)

private theorem exterior_unit_left (X Y : V) (u : Y.rationalCohomology 5) :
    externalCup (pointsMap (nativeProductFst X Y)) (pointsMap (nativeProductSnd X Y)) 0 5
      (unit X ⊗ₜ[ℚ] u) = pullback (nativeProductSnd X Y) 5 u := by
  rw [externalCup_tmul]
  change cup (nativeProduct X Y) 0 5 (pullback (nativeProductFst X Y) 0 (unit X))
    (pullback (nativeProductSnd X Y) 5 u) = _
  rw [pullback_cupUnit]
  simpa only [cohomologyCast,LinearMap.id_apply] using
    cohomologyCupUnit_cup (R := ℚ) (TopCat.toSSet.obj (TopCat.of (nativeProduct X Y).analyticSpace))
      (pullback (nativeProductSnd X Y) 5 u)

private theorem pairing_pushforward_swap {U W : V} (f : U.toOver ⟶ W.toOver)
    (a b n : ℕ) (hU : a + n = 2 * U.complexDimension) (hW : b + n = 2 * W.complexDimension)
    (hpar : a % 2 = b % 2)
    (v : W.rationalCohomology n) (x : U.rationalCohomology a) :
    pairing U n a (by omega) (pullback f n v) x =
      pairing W n b (by omega) v (pushforward f a b n hU hW x) := by
  rw [pairing_graded_comm U n a (by omega) hU, pairing_graded_comm W n b (by omega) hW]
  have he : (-1 : ℚ) ^ (n * a) = (-1 : ℚ) ^ (n * b) := by
    rw [neg_one_pow_eq_pow_mod_two (n * a),neg_one_pow_eq_pow_mod_two (n * b),
      Nat.mul_mod n a 2,Nat.mul_mod n b 2,hpar]
  rw [he,pairing_pushforward]

/-- A correction with its cycle on the native product remains algebraic
after pullback to any smooth projective fivefold. The comparison is
normalized by a nonzero rational scalar common to all its classes. -/
theorem exists_curveCorrespondence_pullback {C X Y : V}
    (hC : C.complexDimension = 1) (hX : X.complexDimension = 5) (hY : Y.complexDimension = 5)
    (f : X.toOver ⟶ Y.toOver) (z : RationalDimensionCycle (nativeProduct C Y) 3) :
    ∃ (κ : ℚ) (z' : RationalDimensionCycle (nativeProduct C X) 3), κ ≠ 0 ∧
      (nativeCurveCycle hC hX z').forward =
        κ • (pullback f 5).comp (nativeCurveCycle hC hY z).forward := by
  let P := nativeProduct C X
  let Q := nativeProduct C Y
  let p := nativeProductFst C X
  let q := nativeProductSnd C X
  let p' := nativeProductFst C Y
  let q' := nativeProductSnd C Y
  let w : P.toOver ⟶ Q.toOver := lift p (q ≫ f)
  have hp : w ≫ p' = p := lift_fst _ _
  have hq : w ≫ q' = q ≫ f := lift_snd _ _
  have hP : P.complexDimension = 6 := by rw [nativeProduct_dim,hC,hX]
  have hQ : Q.complexDimension = 6 := by rw [nativeProduct_dim,hC,hY]
  let : PathConnectedSpace C.analyticSpace := integralProjective_analyticPathConnected C
  let : PathConnectedSpace X.analyticSpace := integralProjective_analyticPathConnected X
  let : PathConnectedSpace Y.analyticSpace := integralProjective_analyticPathConnected Y
  let : PathConnectedSpace P.analyticSpace := integralProjective_analyticPathConnected P
  let : PathConnectedSpace Q.analyticSpace := integralProjective_analyticPathConnected Q
  obtain ⟨κ,hκ,hprod⟩ := exists_product_pushforward_factor p q p' q'
    (nativeProductPointIso C X) (nativeProductPointIso C Y)
    (nativeProductPointIso_fst C X) (nativeProductPointIso_snd C X)
    (nativeProductPointIso_fst C Y) (nativeProductPointIso_snd C Y)
    (nativeProduct_dim C X) (nativeProduct_dim C Y)
  have hX₅ : 5 + 5 = 2 * X.complexDimension := by omega
  have hY₅ : 5 + 5 = 2 * Y.complexDimension := by omega
  have hP₅ : 5 + 7 = 2 * P.complexDimension := by omega
  have hQ₅ : 5 + 7 = 2 * Q.complexDimension := by omega
  have hP₇ : 7 + 5 = 2 * P.complexDimension := by omega
  have hQ₇ : 7 + 5 = 2 * Q.complexDimension := by omega
  have hUnit : pushforward (𝟙 C.toOver) 0 0 2 (by omega) (by omega) (unit C) = unit C :=
    pushforward_id C 0 2 (by omega) _
  have hPr (b : X.rationalCohomology 5) :
      pushforward w 5 5 7 hP₅ hQ₅ (pullback q 5 b) =
        κ • pullback q' 5 (pushforward f 5 5 5 hX₅ hY₅ b) := by
    have h := hprod (𝟙 C.toOver) f w (hp.trans (Category.comp_id p).symm) hq
      0 5 0 5 2 5 (by omega) hX₅ (by omega) hY₅ (unit C) b
    rw [hUnit,exterior_unit_left C X,exterior_unit_left C Y] at h
    exact h
  have hBC (b : Q.rationalCohomology 7) :
      pushforward q 7 5 5 hP₇ hX₅ (pullback w 7 b) =
        κ • pullback f 5 (pushforward q' 7 5 5 hQ₇ hY₅ b) := by
    apply eq_of_pairing_eq X 5 5 hX₅
    intro t
    rw [pairing_pushforward,pairing_pushforward_swap w 5 5 7 hP₅ hQ₅ rfl,hPr]
    let a := pullback q' 5 (pushforward f 5 5 5 hX₅ hY₅ t)
    let c := pullback f 5 (pushforward q' 7 5 5 hQ₇ hY₅ b)
    change pairingLinear Q 7 5 hQ₇ b (κ • a) = pairingLinear X 5 5 hX₅ (κ • c) t
    rw [map_smul,map_smul,LinearMap.smul_apply]
    change κ • pairing Q 7 5 hQ₇ b a = κ • pairing X 5 5 hX₅ c t
    dsimp only [a,c]
    rw [← pairing_pushforward q' 7 5 5 hQ₇ hY₅,
      ← pairing_pushforward_swap f 5 5 5 hX₅ hY₅ rfl]
  have hzAlg : Q.rationalCycleClass 3 z ∈ Q.geometricAlgebraicClasses 3 := by
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact ⟨z,rfl⟩
  obtain ⟨z',hz⟩ := evenPullback_preserves_algebraic w 3 (Q.rationalCycleClass 3 z) hzAlg
  have hz' : P.rationalCycleClass 3 z' = pullback w 6 (Q.rationalCycleClass 3 z) := by
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact hz
  refine ⟨κ,z',hκ,LinearMap.ext fun a => ?_⟩
  let u := cup Q 1 6 (pullback p' 1 a) (Q.rationalCycleClass 3 z)
  have hu : cup P 1 6 (pullback p 1 a) (P.rationalCycleClass 3 z') = pullback w 7 u := by
    rw [hz',← hp,← pullback_comp_eval]
    exact (Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback
      (pointsMap w) 1 6 (pullback p' 1 a) (Q.rationalCycleClass 3 z)).symm
  change pushforward q 7 5 5 hP₇ hX₅
      (cup P 1 6 (pullback p 1 a) (P.rationalCycleClass 3 z')) = _
  rw [hu,hBC]
  rfl

/-- Push, pull and push along the legs of a projective graph transfer
preserve realization by actual curve correspondences. -/
theorem exists_curveCorrespondence_graphTransfer {C X W D Y : V}
    (Z : CurveCorrespondence C X)
    (hW : W.complexDimension = 5) (hD : D.complexDimension = 5) (hY : Y.complexDimension = 5)
    (π : X.toOver ⟶ W.toOver) (q : D.toOver ⟶ W.toOver) (p : D.toOver ⟶ Y.toOver) :
    ∃ (κ : ℚ) (z : RationalDimensionCycle (nativeProduct C Y) 3), κ ≠ 0 ∧
      (nativeCurveCycle Z.curveDimension hY z).forward =
        κ • ((pushforward p 5 5 5 (by simp [hD]) (by simp [hY])).comp
          ((pullback q 5).comp ((pushforward π 5 5 5 (by simp [Z.targetDimension]) (by simp [hW])).comp Z.forward))) := by
  obtain ⟨a,ha⟩ := exists_curveCorrespondence_properPush Z hW π
  obtain ⟨κ,b,hκ,hb⟩ := exists_curveCorrespondence_pullback Z.curveDimension hD hW q a
  obtain ⟨z,hz⟩ := exists_curveCorrespondence_properPush (nativeCurveCycle Z.curveDimension hD b) hY p
  refine ⟨κ,z,hκ,?_⟩
  rw [hz,hb,ha]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul]

/-- The entire image of a finite collection of actual curve corrections
remains the image of a finite collection after the compact graph transfer. -/
theorem exists_curveCorrespondences_graphTransfer_range {I : Type} [Fintype I]
    {C : I → V} {X W D Y : V} (Z : ∀ i, CurveCorrespondence (C i) X)
    (hX : X.complexDimension = 5) (hW : W.complexDimension = 5)
    (hD : D.complexDimension = 5) (hY : Y.complexDimension = 5)
    (π : X.toOver ⟶ W.toOver) (q : D.toOver ⟶ W.toOver) (p : D.toOver ⟶ Y.toOver) :
    let F := (pushforward p 5 5 5 (by simp [hD]) (by simp [hY])).comp
      ((pullback q 5).comp (pushforward π 5 5 5 (by simp [hX]) (by simp [hW])))
    ∃ (Z' : ∀ i, CurveCorrespondence (C i) Y),
      (sumForward Z').range = (F.comp (sumForward Z)).range := by
  classical
  let F := (pushforward p 5 5 5 (by simp [hD]) (by simp [hY])).comp
    ((pullback q 5).comp (pushforward π 5 5 5 (by simp [hX]) (by simp [hW])))
  choose κ z hκ hz using fun i => exists_curveCorrespondence_graphTransfer (Z i) hW hD hY π q p
  let Z' (i : I) : CurveCorrespondence (C i) Y := nativeCurveCycle (Z i).curveDimension hY (z i)
  have h (a : CurveCohomology C) :
      sumForward Z' a = F (sumForward Z (fun i => κ i • a i)) := by
    simp only [sumForward,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul]
    exact DFunLike.congr_fun (hz i) (a i)
  refine ⟨Z',?_⟩
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨fun i => κ i • a i,(h a).symm⟩
  · rintro ⟨a,rfl⟩
    let b : CurveCohomology C := fun i => (κ i)⁻¹ • a i
    have hab : (fun i => κ i • b i) = a := by
      funext i
      exact smul_inv_smul₀ (hκ i) (a i)
    exact ⟨b,(h b).trans (congrArg (fun u => F (sumForward Z u)) hab)⟩

#print axioms exists_curveCorrespondence_pullback
#print axioms exists_curveCorrespondence_graphTransfer
#print axioms exists_curveCorrespondences_graphTransfer_range

end
end Mumford.Betti
