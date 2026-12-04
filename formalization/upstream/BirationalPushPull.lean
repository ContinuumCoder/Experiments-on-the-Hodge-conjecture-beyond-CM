import MumfordUpstream.BettiPushforward
import OAI.AlgebraicGeometry.Cycles.Functoriality.Resolution

/-! # Push-pull for the resolution in the support argument

The fundamental-class degree follows by applying proper cycle functoriality
to the full source and target. This gives the push-pull identity in degree
five used by the common-resolution argument.
-/

namespace Mumford.Betti

open CategoryTheory
open AlgebraicGeometry TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Duality.Poincare

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem poincareDuality_unit_eq_fundamental (X : Variety) (n : ℕ)
    (hn : n = 2 * X.complexDimension) :
    (X.poincareDuality 0 n (by simpa only [Nat.zero_add] using hn)).hom
      (UnitCap.cohomologyUnit X) = rationalFundamental X n hn := by
  let H := fun j => (CycleClass.Geometric.LocalHomology.Cycles.integralSingularChains
    (TopCat.of X.analyticSpace)).homology j
  let z := CompactMeaning.complexFundamentalClassInDegree X.complexDimension (M := X.analyticSpace) n hn
  have hcast : (eqToHom (congrArg H (Nat.zero_add n).symm)) z =
      CompactMeaning.complexFundamentalClassInDegree X.complexDimension (M := X.analyticSpace)
        (0 + n) (by simpa only [Nat.zero_add] using hn) := by
    dsimp [z, CompactMeaning.complexFundamentalClassInDegree]
    rw [← ConcreteCategory.comp_apply, eqToHom_trans]
  rw [X.poincareDuality_apply, ← hcast]
  exact UnitCap.Construction.mixedSingularCapHomology_unit (TopCat.of X.analyticSpace) n z

/-- A proper map carrying the generic point to the generic point pushes
the fundamental class by its algebraic degree. -/
theorem fundamental_pushforward_of_genericPoint {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hf : AlgebraicGeometry.IsProper f.left)
    (hη : f.left (genericPoint X.carrier) = genericPoint Y.carrier)
    (n : ℕ) (hX : n = 2 * X.complexDimension) (hY : n = 2 * Y.complexDimension) :
    singularHomologyPushforward (R := ℚ) (pointsMap f) n (rationalFundamental X n hX) =
      (f.left.residueDegree (genericPoint X.carrier) : ℚ) • rationalFundamental Y n hY := by
  let S := Support.Construction.fullCycleSupport X
  let T := Support.Construction.fullCycleSupport Y
  have hd : 0 + Y.complexDimension = 0 + X.complexDimension := by omega
  have himage : UnitCap.imageSupport f S = T.1 := by
    apply irreducibleSetEquivPoints.injective
    change irreducibleSetEquivPoints (irreducibleSetEquivPoints.symm (f.left S.genericPoint)) = T.genericPoint
    rw [OrderIso.apply_symm_apply, Resolution.Construction.fullCycleSupport_genericPoint,
      Resolution.Construction.fullCycleSupport_genericPoint, hη]
  have hs : Foundations.Scheme.SupportDimension.supportTranscendenceDimension (UnitCap.imageSupport f S) Y.structureMap =
      Foundations.Scheme.SupportDimension.supportTranscendenceDimension S.1 X.structureMap := by
    rw [himage]
    have hS := S.dimension_add_codimension
    have hT := T.dimension_add_codimension
    rw [← X.complexDimension_eq_transcendenceDimension, Nat.add_zero] at hS
    rw [← Y.complexDimension_eq_transcendenceDimension, Nat.add_zero] at hT
    omega
  have ht : ImageOpen.Construction.imageCycleSupport f 0 0 hd S hs = T :=
    Subtype.ext himage
  have h := DimensionPreserving.Construction.poincareClass_push_degree_of_dimension_eq
    f hf 0 0 hd S hs n (by simpa only [Nat.zero_add] using hX) (by simpa only [Nat.zero_add] using hY)
  rw [ht, Resolution.Construction.fullCycleSupport_genericPoint,
    SupportClass.Construction.fullCycleSupport_geometricCycleClass,
    SupportClass.Construction.fullCycleSupport_geometricCycleClass,
    poincareDuality_unit_eq_fundamental X n hX, poincareDuality_unit_eq_fundamental Y n hY] at h
  exact h

theorem pushforward_pullback_of_genericPoint {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hf : AlgebraicGeometry.IsProper f.left)
    (hη : f.left (genericPoint X.carrier) = genericPoint Y.carrier)
    (p n : ℕ) (hX : p + n = 2 * X.complexDimension) (hY : p + n = 2 * Y.complexDimension)
    (a : Y.rationalCohomology p) :
    pushforward f p p n hX hY (pullback f p a) = (f.left.residueDegree (genericPoint X.carrier) : ℚ) • a :=
  pushforward_pullback_of_degree f p n hX hY _ (fundamental_pushforward_of_genericPoint f hf hη (p + n) hX hY) a

/-- A proper resolution of the whole target pushes the actual rational
fundamental class to the fundamental class. -/
theorem fundamental_pushforward_of_resolution {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hf : AlgebraicGeometry.IsProper f.left) (hres : UnitCap.Resolves f (Support.Construction.fullCycleSupport Y))
    (n : ℕ) (hX : n = 2 * X.complexDimension) (hY : n = 2 * Y.complexDimension) :
    singularHomologyPushforward (R := ℚ) (pointsMap f) n (rationalFundamental X n hX) =
      rationalFundamental Y n hY := by
  let T := Support.Construction.fullCycleSupport Y
  have hη := (BirationalDegree.Construction.resolves_genericPoint T f hres).trans
    (Resolution.Construction.fullCycleSupport_genericPoint Y)
  have h := fundamental_pushforward_of_genericPoint f hf hη n hX hY
  simpa only [BirationalDegree.Construction.resolves_residueDegree T f hres, Nat.cast_one, one_smul] using h

/-- The all-degree Betti pushforward is a left inverse of pullback for a
proper resolution of the whole target. -/
theorem pushforward_pullback_of_resolution {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hf : AlgebraicGeometry.IsProper f.left) (hres : UnitCap.Resolves f (Support.Construction.fullCycleSupport Y))
    (p n : ℕ) (hX : p + n = 2 * X.complexDimension) (hY : p + n = 2 * Y.complexDimension)
    (a : Y.rationalCohomology p) :
    pushforward f p p n hX hY (pullback f p a) = a := by
  have hdeg := fundamental_pushforward_of_resolution f hf hres (p + n) hX hY
  simpa only [one_smul] using pushforward_pullback_of_degree f p n hX hY 1 (by simpa only [one_smul] using hdeg) a

#print axioms pushforward_pullback_of_resolution
#print axioms pushforward_pullback_of_genericPoint

end

end Mumford.Betti
