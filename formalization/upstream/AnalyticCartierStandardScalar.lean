import MumfordUpstream.AnalyticCartierConstantRestriction
import MumfordUpstream.AdditiveHolomorphicConstantScalar
import MumfordUpstream.PositiveDerivedImageNaturality

/-! The derived comparison on a regular scheme complement respects
the actual complex scalar action on its additive coefficients. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev B := AddCommGrpCat.{0}
private abbrev T (Z : Over complexBase) := TopCat.of (schemeComplexPoints Z)
private abbrev A (Z : Over complexBase) := (T Z).Sheaf B
private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] := RegularSmoothness.NativeModel Z
local instance standardScalarDerived (X : TopCat.{0}) : HasDerivedCategory (X.Sheaf B) := HasDerivedCategory.standard _
local instance standardScalarNativeDerived (Z : Over complexBase) : HasDerivedCategory (A Z) :=
  HasDerivedCategory.standard _
private abbrev Q (Z : Over complexBase) := DerivedCategory.Plus.Q (C := A Z)
private abbrev a (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  additiveHolomorphicConstantAugmentation (E := E Z) (M := schemeComplexPoints Z)

/-- Scalar multiplication on the ordinary holomorphic cochain complex
of the actual smooth scheme complement. -/
abbrev analyticOrdinaryHolomorphicScalar (U : Over complexBase) [IsIntegral U.left] [Smooth U.hom] (s : ℂ) :=
  additiveHolomorphicCochainScalar (E := E U) (M := schemeComplexPoints U) s

private theorem positiveMap_comp {C : Type*} [Category C] [Abelian C]
    {K L M : CochainComplex C ℕ} (f : K ⟶ L) (g : L ⟶ M) :
    positiveComplexMap (f ≫ g) = positiveComplexMap f ≫ positiveComplexMap g := by
  apply (CochainComplex.Plus.ι C).map_injective
  exact extendMap_comp f g _

private theorem scalar_via_augmented_constants {C : Type*} [Category C] {A B P : C}
    (d : A ⟶ B) (b : B ≅ P) (c : A ≅ P) (v : A ⟶ A) (w : B ⟶ B)
    (h : d ≫ b.hom = c.hom) (hw : v ≫ d = d ≫ w) :
    w ≫ (b.hom ≫ c.inv) = (b.hom ≫ c.inv) ≫ v := by
  have hd : d = c.hom ≫ b.inv := by rw [← h,Category.assoc,b.hom_inv_id,Category.comp_id]
  let : IsIso d := by rw [hd]; infer_instance
  apply (cancel_epi d).mp
  rw [← Category.assoc d w,← hw,Category.assoc v d (b.hom ≫ c.inv), ← Category.assoc d b.hom,
    h,c.hom_inv_id,Category.comp_id,← Category.assoc d, ← Category.assoc d b.hom,h,c.hom_inv_id,Category.id_comp]

/-- The actual holomorphic-to-standard comparison intertwines scalar
multiplication, including the coefficient identification in degree zero. -/
theorem ordinaryHolomorphicStandardComparison_scalar (U : Over complexBase)
    [IsIntegral U.left] [Smooth U.hom] (s : ℂ) :
    (Q U).map (positiveComplexMap (analyticOrdinaryHolomorphicScalar U s)) ≫
      ((ordinaryHolomorphicComplexConstantIso U).hom ≫ (Q U).map (constantCochainPlusIso U).inv) =
      ((ordinaryHolomorphicComplexConstantIso U).hom ≫ (Q U).map (constantCochainPlusIso U).inv) ≫
        complexStandardConstantDerivedScalar (T U) s := by
  let q := Q U
  let d := q.map (positiveComplexMap (a U))
  let b := ordinaryHolomorphicComplexConstantIso U
  let c := q.mapIso (constantCochainPlusIso U)
  let v := complexStandardConstantDerivedScalar (T U) s
  let w := q.map (positiveComplexMap (analyticOrdinaryHolomorphicScalar U s))
  have h : d ≫ b.hom = c.hom := standardAugmentation_comparison U
  have hw : v ≫ d = d ≫ w := by
    change q.map (positiveComplexMap (complexStandardConstantScalar (T U) s)) ≫ d = _
    rw [← q.map_comp,← q.map_comp,← positiveMap_comp,← positiveMap_comp]
    exact congrArg (fun f => q.map (positiveComplexMap f))
      (additiveHolomorphicConstantAugmentation_scalar (E := E U) (M := schemeComplexPoints U) s)
  exact scalar_via_augmented_constants d b c v w h hw

variable {U Y : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (j : U ⟶ Y) [IsOpenImmersion j.left]

private abbrev j₀ := schemeComplexPointsFunctor.map j
private abbrev P := TopCat.Sheaf.pushforward B (j₀ j)
local instance standardScalarPushAdditive : (P j).Additive := ⟨by intros; rfl⟩
private abbrev R := (P j).rightDerivedFunctorPlus

variable {D : Scheme.{0}} (i : D ⟶ Y.left)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (hdis : ∀ x : D, i x ∉ j.left.opensRange)

private abbrev L := analyticCartierLogAdditiveTerm i hI
private abbrev m := analyticCartierLogOrdinaryTermMap j i hI hdis
private abbrev stalk (x : T Y) := TopCat.Sheaf.forget B (T Y) ⋙ TopCat.Presheaf.stalkFunctor B x

variable [∀ n, Mono (m j i hI hdis n)]
  (hd : ∀ (n : ℕ) (x : T Y) (a : (stalk x).obj (L i hI n)),
    ∃ b : (stalk x).obj (L i hI (n+1)),
      (stalk x).map (m j i hI hdis (n+1)) b =
        (stalk x).map (m j i hI hdis n ≫ (analyticOpenHolomorphicCochains j).d n (n+1)) a)

private abbrev Log := analyticCartierLogCochain j i hI hdis hd
private abbrev I := analyticCartierLogCochainInclusion j i hI hdis hd

/-- A scalar-compatible log inclusion gives the same scalar on the
standard additive derived coefficients of the complement. -/
theorem analyticLogToStandardComplement_scalar_of_inclusion (s : ℂ)
    (φ : Log j i hI hdis hd ⟶ Log j i hI hdis hd)
    (h : φ ≫ I j i hI hdis hd = I j i hI hdis hd ≫
      ((P j).mapHomologicalComplex (.up ℕ)).map (analyticOrdinaryHolomorphicScalar U s)) :
    (Q Y).map (positiveComplexMap φ) ≫ analyticLogToStandardComplement j i hI hdis hd =
      analyticLogToStandardComplement j i hI hdis hd ≫ (R j).map (complexStandardConstantDerivedScalar (T U) s) := by
  let q := Q U
  let p := P j
  let R := R j
  let b := (ordinaryHolomorphicComplexConstantIso U).hom
  let c := q.map (constantCochainPlusIso U).inv
  let a := analyticOrdinaryHolomorphicScalar U s
  let v := complexStandardConstantDerivedScalar (T U) s
  let o := analyticOrdinaryHolomorphicCochains U
  let l := Log j i hI hdis hd
  let i₀ : l ⟶ (p.mapHomologicalComplex (.up ℕ)).obj o := I j i hI hdis hd
  let d := positiveCochainToRightDerivedPushforward p l o i₀
  have h₁ : (Q Y).map (positiveComplexMap φ) ≫ d = d ≫ R.map (q.map (positiveComplexMap a)) := by
    let v := positiveCochainToRightDerivedPushforward p l o
    have ha := positiveCochainToRightDerivedPushforward_precomp p φ i₀
    have hb := positiveCochainToRightDerivedPushforward_postcomp p i₀ a
    exact ha.trans ((congrArg v h).trans hb.symm)
  have h₂ : q.map (positiveComplexMap a) ≫ (b ≫ c) = (b ≫ c) ≫ v :=
    ordinaryHolomorphicStandardComparison_scalar U s
  change (Q Y).map (positiveComplexMap φ) ≫ ((d ≫ R.map b) ≫ R.map c) =
    ((d ≫ R.map b) ≫ R.map c) ≫ R.map v
  simp only [Category.assoc, ← R.map_comp]
  rw [← Category.assoc (Q Y |>.map (positiveComplexMap φ)),h₁,Category.assoc,← R.map_comp,h₂,R.map_comp]
  exact congrArg (d ≫ ·) ((R.map_comp (b ≫ c) v).symm.trans (congrArg R.map (Category.assoc b c v)))

#print axioms ordinaryHolomorphicStandardComparison_scalar
#print axioms analyticLogToStandardComplement_scalar_of_inclusion

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
