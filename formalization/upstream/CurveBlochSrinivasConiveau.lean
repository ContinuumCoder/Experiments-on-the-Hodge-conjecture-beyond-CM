import MumfordUpstream.ProjectiveRationalConnectedness
import MumfordUpstream.NativeProjectiveProduct
import MumfordUpstream.BettiProjectionFormula
import MumfordUpstream.BettiPushforwardComposition
import MumfordUpstream.SupportedPushforward
import OAI.AlgebraicTopology.Cohomology.Singular.Contractible

/-! The Betti consequence of a decomposition of the diagonal supported on
the inverse image of a divisor under the second projection. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory
open Mumford.Coniveau
open Mumford.GeometricCorrespondences (nativeProduct nativeProductFst nativeProductSnd nativeProduct_dim)
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Products.CupCohomologyAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000

private abbrev base := Over.mk (𝟙 Foundations.Scheme.ProjectiveSpace.complexBase)
private abbrev Q := ModuleCat.of ℚ ℚ

private def baseMap (X : Variety) : X.toOver ⟶ base :=
  Over.homMk X.toOver.hom (Category.comp_id _)

/-- The constant endomorphism at a complex point of the variety. -/
def constantPoint (X : Variety) (x : schemeComplexPoints X.toOver) : X.toOver ⟶ X.toOver :=
  baseMap X ≫ x

private theorem pullback_constantPoint {X : Variety} (x : schemeComplexPoints X.toOver)
    (r : ℕ) (hr : r ≠ 0) (a : X.rationalCohomology r) : pullback (constantPoint X x) r a = 0 := by
  let k := baseMap X
  let F := schemeComplexPointsFunctor
  let : Subsingleton (schemeComplexPoints base) := ⟨fun f g =>
    Over.OverMorphism.ext ((Category.comp_id f.left).symm.trans (f.w.trans
      (g.w.symm.trans (Category.comp_id g.left))))⟩
  let : Subsingleton (F.obj base : Type) := inferInstanceAs (Subsingleton (schemeComplexPoints base))
  let : Subsingleton (Basic.singularCohomology Q (F.obj base) r) := ModuleCat.subsingleton_of_isZero
    (Contractible.isZero_singularCohomology_of_totallyDisconnected Q (F.obj base) r hr)
  change Functor.singularCohomologyPullback Q (F.map (k ≫ x)) r a = 0
  rw [F.map_comp]
  have h := ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q (F.map k) (F.map x) r) a
  have hz : Functor.singularCohomologyPullback Q (F.map x) r a = 0 := Subsingleton.elim _ _
  exact h.trans (by rw [ConcreteCategory.comp_apply, hz, map_zero])

private def graphUnitPushforward {X P : Variety} (j : X.toOver ⟶ P.toOver)
    (hP : P.complexDimension = X.complexDimension + X.complexDimension) :
    P.rationalCohomology (X.complexDimension + X.complexDimension) :=
  pushforward j 0 (X.complexDimension + X.complexDimension)
    (2 * X.complexDimension) (by omega) (by omega)
    (Cycles.Functoriality.UnitCap.cohomologyUnit X)

/-- The class of the graph with its variable point in the second factor. -/
def projectiveRightGraphClass (X : Variety) (f : X.toOver ⟶ X.toOver) :
    (nativeProduct X X).rationalCohomology (X.complexDimension + X.complexDimension) :=
  graphUnitPushforward (P := nativeProduct X X) (lift f (𝟙 X.toOver)) (nativeProduct_dim X X)

/-- The Betti realization of the Bloch–Srinivas decomposition, transposed
so that the proper support lies in the target factor. The rational
coefficients absorb the nonzero multiple of the diagonal. -/
def RationalConnectivityBettiDiagonal : Prop :=
  ∀ (X : Variety), RationallyConnected X →
    ∃ (x : schemeComplexPoints X.toOver) (D : Support X 1)
      (Z : RationalDimensionCycle (nativeProduct X X) X.complexDimension),
      (∀ P ∈ Z.support, Set.MapsTo (pointsMap (nativeProductSnd X X))
        (Set.range P.analyticInclusion) D.points) ∧
      (nativeProduct X X).rationalCycleClass X.complexDimension Z =
        projectiveRightGraphClass X (𝟙 X.toOver) - projectiveRightGraphClass X (constantPoint X x)

private theorem graphUnitPushforward_acts {X P : Variety} (j : X.toOver ⟶ P.toOver)
    (p q : P.toOver ⟶ X.toOver) (f : X.toOver ⟶ X.toOver)
    (hp : j ≫ p = f) (hq : j ≫ q = 𝟙 X.toOver)
    (hP : P.complexDimension = X.complexDimension + X.complexDimension)
    (m n : ℕ) (hn : m + n = 2 * X.complexDimension) (a : X.rationalCohomology m) :
    pushforward q (X.complexDimension + X.complexDimension + m) m n (by omega) hn
      (singularCohomologyCup (R := ℚ) (TopCat.of P.analyticSpace)
        (X.complexDimension + X.complexDimension) m (graphUnitPushforward j hP)
        (pullback p m a)) = pullback f m a := by
  let d := X.complexDimension
  have hd : P.complexDimension = d + d := hP
  let u := Cycles.Functoriality.UnitCap.cohomologyUnit X
  have hnum : m + n = 2 * d := hn
  have hj : graphUnitPushforward j hP = pushforward j 0 (d + d) (m + n)
      (by omega) (by omega) u := by
    let I := {m : ℕ // m = 2 * d}
    let C (m : I) : P.rationalCohomology (d + d) :=
      pushforward j 0 (d + d) m.val (by have := m.property; omega)
        (by have := m.property; omega) u
    let k : I := ⟨2 * d, rfl⟩
    let k' : I := ⟨m + n, hnum⟩
    have hm : k = k' := Subtype.ext hnum.symm
    change C k = C k'
    exact congrArg C hm
  have ht : (d + d + m) + n = 2 * P.complexDimension := by omega
  have h0n : (0 + m) + n = 2 * X.complexDimension := by simpa only [Nat.zero_add] using hn
  let b := pullback p m a
  let c := singularCohomologyCup (R := ℚ) (TopCat.of X.analyticSpace) 0 m u (pullback j m b)
  let L := pushforward q (d + d + m) m n ht hn
  let M := (singularCohomologyCup (R := ℚ) (TopCat.of P.analyticSpace) (d + d) m).flip b
  have hproj : pushforward j (0 + m) (d + d + m) n h0n ht c =
      M (pushforward j 0 (d + d) (m + n) (by omega) (by omega) u) :=
    pushforward_cup_pullback j 0 (d + d) m n h0n ht (by omega) (by omega) u b
  have hId {a : ℕ} (e : a = m) (ha : a + n = 2 * X.complexDimension) (x : X.rationalCohomology a) :
      pushforward (𝟙 X.toOver) a m n ha hn x =
        cohomologyCast (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) Q e x := by
    subst a
    exact pushforward_id X m n hn x
  calc
    L (M (graphUnitPushforward j hP)) = L (pushforward j (0 + m) (d + d + m) n h0n ht c) :=
      congrArg L ((congrArg M hj).trans hproj.symm)
    _ = pushforward (j ≫ q) (0 + m) m n h0n hn c :=
      pushforward_comp_eval j q (0 + m) (d + d + m) m n h0n ht hn c
    _ = pushforward (𝟙 X.toOver) (0 + m) m n h0n hn c :=
      congrArg (fun g => pushforward g (0 + m) m n h0n hn c) hq
    _ = cohomologyCast (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) Q (Nat.zero_add m) c :=
      hId (Nat.zero_add m) h0n c
    _ = pullback j m b :=
      cohomologyCupUnit_cup (R := ℚ) (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) (p := m)
        (pullback j m b)
    _ = pullback (j ≫ p) m a := pullback_comp_eval j p m a
    _ = pullback f m a := congrArg (fun g => pullback g m a) hp

private theorem graphClass_acts {X : Variety} (f : X.toOver ⟶ X.toOver)
    (m n : ℕ) (hn : m + n = 2 * X.complexDimension) (a : X.rationalCohomology m) :
    pushforward (nativeProductSnd X X) (X.complexDimension + X.complexDimension + m) m n
      (by rw [nativeProduct_dim]; omega) hn
      (singularCohomologyCup (R := ℚ) (TopCat.of (nativeProduct X X).analyticSpace)
        (X.complexDimension + X.complexDimension) m (projectiveRightGraphClass X f)
        (pullback (nativeProductFst X X) m a)) = pullback f m a :=
  graphUnitPushforward_acts (P := nativeProduct X X) (lift f (𝟙 X.toOver))
    (nativeProductFst X X) (nativeProductSnd X X) f (lift_fst _ _) (lift_snd _ _)
    (nativeProduct_dim X X) m n hn a

theorem projectiveRightDiagonalDifference_acts {X : Variety} (x : schemeComplexPoints X.toOver)
    (m n : ℕ) (hm : m ≠ 0) (hn : m + n = 2 * X.complexDimension) (a : X.rationalCohomology m) :
    pushforward (nativeProductSnd X X) (X.complexDimension + X.complexDimension + m) m n
      (by rw [nativeProduct_dim]; omega) hn
      (singularCohomologyCup (R := ℚ) (TopCat.of (nativeProduct X X).analyticSpace)
        (X.complexDimension + X.complexDimension) m
        (projectiveRightGraphClass X (𝟙 X.toOver) - projectiveRightGraphClass X (constantPoint X x))
        (pullback (nativeProductFst X X) m a)) = a := by
  rw [map_sub, LinearMap.sub_apply, map_sub, graphClass_acts, graphClass_acts,
    pullback_constantPoint x m hm, sub_zero]
  let F := OAI.AlgebraicGeometry.Betti.Scheme.schemeBettiFunctor Q m
  exact ConcreteCategory.congr_hom (F.map_id (Opposite.op X.toOver)) a

private theorem cycleClass_mem_supported {X : Variety} {d : ℕ} (z : RationalDimensionCycle X d)
    (Z : Set X.analyticSpace) (hZ : ∀ A ∈ z.support, Set.range A.analyticInclusion ⊆ Z) :
    X.rationalCycleClass d z ∈ supportedCohomology X Z (d + d) := by
  rw [X.rationalCycleClass_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun A hA => Submodule.smul_mem _ _ ?_
  apply supportedCohomology_mono X (hZ A hA) (d + d)
  have hCast {p q : ℕ} (e : p = q) (a : relativeSingularCohomology Q (TopCat.of X.analyticSpace)
      (Set.range A.analyticInclusion)ᶜ p) :
      cast (congrArg (fun i => (X.rationalCohomology i : Type)) e)
        (relativeCohomologyInclusion Q (TopCat.of X.analyticSpace) (Set.range A.analyticInclusion)ᶜ p a) ∈
        supportedCohomology X (Set.range A.analyticInclusion) q := by
    cases e
    exact ⟨a, rfl⟩
  exact hCast (two_mul d) A.rationalSupportedCycleClass

/-- A diagonal decomposed over a point and a divisor supports all
positive-degree cohomology on the divisor. -/
theorem rationalConnectivityConiveau_of_bettiDiagonal (h : RationalConnectivityBettiDiagonal)
    (X : Variety) (hX : RationallyConnected X) (m : ℕ) (hm : m ≠ 0) :
    geometricConiveau X 1 m = ⊤ := by
  by_cases hd : m ≤ 2 * X.complexDimension
  · obtain ⟨x, D, z, hS, hz⟩ := h X hX
    let P := nativeProduct X X
    let p := nativeProductFst X X
    let q := nativeProductSnd X X
    let k := X.complexDimension + X.complexDimension
    let n := 2 * X.complexDimension - m
    have hp : P.complexDimension = k := nativeProduct_dim X X
    have hn : m + n = 2 * X.complexDimension := by omega
    let S := (pointsMap q) ⁻¹' D.points
    have hClosed : IsClosed S := D.isClosed_points.preimage (pointsMap q).hom.continuous
    have hClass : P.rationalCycleClass X.complexDimension z ∈ supportedCohomology P S k :=
      cycleClass_mem_supported z S hS
    apply top_unique
    intro a _
    have hAll : pullback p m a ∈ supportedCohomology P Set.univ m := by
      rw [supportedCohomology_eq_ker, Set.compl_univ, LinearMap.mem_ker]
      let : Subsingleton (Basic.singularCohomology Q (TopCat.of (∅ : Set P.analyticSpace)) m) :=
        ModuleCat.subsingleton_of_isZero (Contractible.isZero_singularCohomology_of_totallyDisconnected Q _ m hm)
      exact Subsingleton.elim _ _
    have hCup : singularCohomologyCup (R := ℚ) (TopCat.of P.analyticSpace) k m
        (P.rationalCycleClass X.complexDimension z) (pullback p m a) ∈ supportedCohomology P S (k + m) := by
      simpa only [Set.inter_univ] using cup_mem_supportedCohomology P hClosed isClosed_univ k m hClass hAll
    have htop : (k + m) + n = 2 * P.complexDimension := by
      change X.complexDimension + X.complexDimension + m + n = _
      rw [hp]
      change X.complexDimension + X.complexDimension + m + n =
        2 * (X.complexDimension + X.complexDimension)
      omega
    have ha := pushforward_transports_supportedCohomology_in_degree q (k + m) m n htop hn
      hClosed D.isClosed_points (fun _ h => h) hCup
    have he : pushforward q (k + m) m n htop hn
        (singularCohomologyCup (R := ℚ) (TopCat.of P.analyticSpace) k m
          (P.rationalCycleClass X.complexDimension z) (pullback p m a)) = a := by
      rw [hz]
      exact projectiveRightDiagonalDifference_acts x m n hm hn a
    rw [he] at ha
    exact SetLike.le_def.mp (le_iSup (fun D : Support X 1 => supportedCohomology X D.points m) D) ha
  · have h0 : Subsingleton (X.rationalCohomology m) := ModuleCat.subsingleton_of_isZero
      (X.singularCohomology_isZero_above_dimension m (by omega))
    exact top_unique (fun a _ => (Subsingleton.elim a 0).symm ▸ Submodule.zero_mem _)

theorem rationalConnectivityConiveauThree_of_bettiDiagonal (h : RationalConnectivityBettiDiagonal) :
    RationalConnectivityConiveauThree :=
  fun X hX => rationalConnectivityConiveau_of_bettiDiagonal h X hX 3 (by decide)

#print axioms rationalConnectivityConiveau_of_bettiDiagonal
#print axioms rationalConnectivityConiveauThree_of_bettiDiagonal

end
end Mumford.Betti
