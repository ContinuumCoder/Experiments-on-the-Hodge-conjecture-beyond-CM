import MumfordUpstream.AnalyticCartierDerivedRestriction
import MumfordUpstream.AdditiveHolomorphicConstantCochain

/-! The derived realization of actual logarithmic forms on the
complement extends the genuine restriction of standard constants. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev B := AddCommGrpCat.{0}
private abbrev T (Z : Over complexBase) := schemeComplexPointsFunctor.obj Z
private abbrev A (Z : Over complexBase) := (T Z).Sheaf B
private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] := RegularSmoothness.NativeModel Z
private abbrev C (Z : Over complexBase) := (CochainComplex.single₀ (A Z)).obj (complexSupportConstant (T Z))
private abbrev P₀ (Z : Over complexBase) := sheafForget (T Z)
local instance shapeDerived (Z : Over complexBase) : HasDerivedCategory (A Z) :=
  HasDerivedCategory.standard _
local instance shapeForgetZero (Z : Over complexBase) : (P₀ Z).PreservesZeroMorphisms := ⟨by intros; rfl⟩
private abbrev Q (Z : Over complexBase) := DerivedCategory.Plus.Q (C := A Z)
private abbrev O := analyticOrdinaryHolomorphicCochains

variable {U Y : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (j : U ⟶ Y) [IsOpenImmersion j.left]

private abbrev j₀ := schemeComplexPointsFunctor.map j
private abbrev P := TopCat.Sheaf.pushforward B (j₀ j)
local instance constantOpenPushAdditive : (P j).Additive := ⟨by intros; rfl⟩
private abbrev Rp := (P j).rightDerivedFunctorPlus
private abbrev f := schemeComplexPoints.map j
private abbrev h := contMDiff_nativeScheme_map j ∞
private abbrev a (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :
    C Z ⟶ O Z := additiveHolomorphicConstantAugmentation (E := E Z) (M := schemeComplexPoints Z)
private abbrev aC (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :
    C Z ≅ ordinaryComplexConstantCochain Z := additiveHolomorphicConstantCochainIso (T Z)

/-- Standard additive constants in the two positive cochain models. -/
def constantCochainPlusIso (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :
    positiveComplex (C Z) ≅ positiveComplex (ordinaryComplexConstantCochain Z) :=
  (CochainComplex.Plus.fullyFaithfulι (A Z)).preimageIso
    ((ComplexShape.embeddingUpIntGE 0).extendFunctor (A Z) |>.mapIso (aC Z))

private theorem positiveMap_comp {Z : Over complexBase} {M N P : CochainComplex (A Z) ℕ}
    (f : M ⟶ N) (g : N ⟶ P) :
    positiveComplexMap (f ≫ g) = positiveComplexMap f ≫ positiveComplexMap g := by
  apply (CochainComplex.Plus.ι (A Z)).map_injective
  exact HomologicalComplex.extendMap_comp _ _ _

/-- On the standard augmentation the derived holomorphic comparison
is the coefficient identification in degree zero. -/
theorem standardAugmentation_comparison (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :
    (Q Z).map (positiveComplexMap (a Z)) ≫ (ordinaryHolomorphicComplexConstantIso Z).hom =
      (Q Z).map (constantCochainPlusIso Z).hom := by
  let q := Q Z
  let b := (ordinaryHolomorphicComplexConstantIso Z)
  let t := (constantCochainPlusIso Z).hom
  let s := positiveComplexMap (((P₀ Z).mapHomologicalComplex (.up ℕ)).map
      (holomorphicConstantAugmentation (E Z) (schemeComplexPoints Z)))
  have ht : t = positiveComplexMap (aC Z).hom := rfl
  have h₀ : positiveComplexMap (a Z) = t ≫ s :=
    (congrArg positiveComplexMap (additiveHolomorphicConstantAugmentation_factor
      (E := E Z) (M := schemeComplexPoints Z))).trans
      ((positiveMap_comp (aC Z).hom _).trans (congrArg (· ≫ s) ht.symm))
  have h₁ : b.inv = q.map s := ordinaryHolomorphicComplexConstantIso_inv Z
  rw [h₀,q.map_comp,Category.assoc,← h₁,b.inv_hom_id,Category.comp_id]

/-- Restriction of the standard constants in the coordinate-free
scheme-complement presentation, through the literal complex of sheaves. -/
def analyticOrdinaryToStandardComplement :=
  analyticOrdinaryToDerivedComplement j ≫
    (Rp j).map ((Q U).map (constantCochainPlusIso U).inv)

theorem analyticOrdinaryToStandardComplement_constants :
    (Q Y).map (positiveComplexMap (a Y)) ≫ analyticOrdinaryToStandardComplement j =
      positiveCochainToRightDerivedPushforward (P j) (C Y) (C U) (complexConstantRestrictionNat (j₀ j)) := by
  let b := analyticOrdinaryHolomorphicRestriction j
  let c := complexConstantRestrictionNat (j₀ j)
  let Z := positiveCochainToRightDerivedPushforward (P j)
  let q := Q Y
  let r := Rp j
  let hC := (ordinaryHolomorphicComplexConstantIso U).hom
  let e := (Q U).mapIso (constantCochainPlusIso U)
  have hn : a Y ≫ b = c ≫ ((P j).mapHomologicalComplex (.up ℕ)).map (a U) :=
    additiveHolomorphicConstantAugmentation_restrict (f j) (h j)
  have h₁ : q.map (positiveComplexMap (a Y)) ≫ Z (O Y) (O U) b = Z (C Y) (O U) (a Y ≫ b) :=
    positiveCochainToRightDerivedPushforward_precomp (P j) (K := C Y) (K' := O Y) (L := O U) (a Y) b
  have h₂ : Z (C Y) (C U) c ≫ r.map ((Q U).map (positiveComplexMap (a U))) =
      Z (C Y) (O U) (c ≫ ((P j).mapHomologicalComplex (.up ℕ)).map (a U)) :=
    positiveCochainToRightDerivedPushforward_postcomp (P j) (K := C Y) (L := C U) (L' := O U) c (a U)
  let d := (Q U).map (positiveComplexMap (a U))
  have h₀ : d ≫ hC = e.hom := standardAugmentation_comparison U
  have h₃ : r.map d ≫ r.map hC ≫ r.map e.inv = 𝟙 _ := by
    calc
      _ = r.map (d ≫ (hC ≫ e.inv)) :=
        (congrArg (r.map d ≫ ·) (r.map_comp hC e.inv).symm).trans (r.map_comp d (hC ≫ e.inv)).symm
      _ = r.map ((d ≫ hC) ≫ e.inv) := congrArg r.map (Category.assoc _ _ _).symm
      _ = r.map (e.hom ≫ e.inv) := congrArg (fun k => r.map (k ≫ e.inv)) h₀
      _ = _ := (congrArg r.map e.hom_inv_id).trans (r.map_id _)
  change q.map (positiveComplexMap (a Y)) ≫ (Z (O Y) (O U) b ≫ r.map hC) ≫ r.map e.inv = _
  simp only [Category.assoc]
  rw [reassoc_of% h₁,hn,← h₂,Category.assoc,h₃,Category.comp_id]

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

/-- Realize actual Cartier logarithmic cochains on the scheme complement as
the derived restriction with standard additive coefficients. -/
def analyticLogToStandardComplement :=
  analyticCartierLogToDerivedComplement j i hI hdis hd ≫
    (Rp j).map ((Q U).map (constantCochainPlusIso U).inv)

theorem analyticLogToStandardComplement_constants :
    (Q Y).map (positiveComplexMap (a Y ≫ analyticCartierOrdinaryInclusion j i hI hdis hd)) ≫
      analyticLogToStandardComplement j i hI hdis hd =
        positiveCochainToRightDerivedPushforward (P j) (C Y) (C U) (complexConstantRestrictionNat (j₀ j)) := by
  let δ := (Rp j).map ((Q U).map (constantCochainPlusIso U).inv)
  let aug := (Q Y).map (positiveComplexMap (a Y))
  let inc := (Q Y).map (positiveComplexMap (analyticCartierOrdinaryInclusion j i hI hdis hd))
  let d := analyticCartierLogToDerivedComplement j i hI hdis hd
  have h := analyticCartierDerivedRestriction_comp j i hI hdis hd
  rw [positiveMap_comp,Functor.map_comp]
  change (aug ≫ inc) ≫ (d ≫ δ) = _
  simp only [Category.assoc]
  rw [reassoc_of% h]
  exact analyticOrdinaryToStandardComplement_constants j

#print axioms analyticOrdinaryToStandardComplement_constants
#print axioms analyticLogToStandardComplement_constants

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
