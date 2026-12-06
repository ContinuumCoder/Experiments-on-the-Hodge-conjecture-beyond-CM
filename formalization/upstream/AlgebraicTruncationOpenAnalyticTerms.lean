import MumfordUpstream.AlgebraicTruncationOpenRetainedTerms
import MumfordUpstream.OrdinaryAnalyticDirectCoefficient
import MumfordUpstream.ExteriorModuleDeRhamPullback
import MumfordUpstream.AdditiveHypercohomologyPushforwardComposition

/-! Restricting the filtered algebraic complex, then taking its
holomorphic realization, is literal exterior restriction in each
retained degree. -/

namespace MumfordUpstream.AlgebraicTruncationDerivedOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.AlgebraicTruncationAnalyticClass MumfordUpstream.ComplexDerivedGlobalRestriction
open MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.TopologicalCochainPushforward MumfordUpstream.LastTermHypercohomologyPushforward
open MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

variable {X Y : Over complexBase} (j : X ⟶ Y) [IsOpenImmersion j.left]
  [IsIntegral X.left] [IsIntegral Y.left] [Smooth X.hom] [Smooth Y.hom]
  [MetrizableSpace (schemeComplexPoints X)] [MetrizableSpace (schemeComplexPoints Y)]

private abbrev B := AddCommGrpCat.{0}
private abbrev P {A C : TopCat.{0}} (p : A ⟶ C) := TopCat.Sheaf.pushforward B p
private abbrev U (X : Over complexBase) := complexSheafUnderlying X.left.toTopCat
private abbrev a := Analytification.Base.analytificationMap X
private abbrev f := j.left.base
private abbrev e (X : Over complexBase) (q : ℕ) := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso X q
private abbrev u (r : ℕ) := underlyingCochainToPushforward (f j) (algebraicTruncationOpenDirectMap j r)
private abbrev v (r : ℕ) := underlyingCochainToPushforward a (algebraicTruncationHolomorphicDirectMap X r)
private abbrev R (r q : ℕ) (hq : r ≤ q) (X : Over complexBase) :=
  (U X).map (algebraicTruncationRetainedIso X r q hq).hom
private abbrev H (X : Over complexBase) := TopCat.of (schemeComplexPoints X)
private abbrev holo (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (q : ℕ) :=
  (complexSheafUnderlying (H X)).obj
    ((Holomorphic.SheafComplex.sheafComplex (RegularSmoothness.NativeModel X) (H X)).X q)
private abbrev c₀ (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (q : ℕ) :
    (U X).obj ((Algebraic.Sheaves.algebraicDeRhamSheafComplex X).X q) ⟶
      (P (Analytification.Base.analytificationMap X)).obj (holo X q) :=
  (U X).map ((Algebraic.HolomorphicSheafMap.algebraicToHolomorphicSheafMap X).f q)
private abbrev t (q : ℕ) := (complexSheafUnderlying (TopCat.of (schemeComplexPoints X))).map
  (nativeHolomorphicDegreeRead X q).hom
private abbrev h (q : ℕ) : (U Y).obj ((Algebraic.Sheaves.algebraicDeRhamSheafComplex Y).X q) ⟶
    (P (f j)).obj ((U X).obj ((Algebraic.Sheaves.algebraicDeRhamSheafComplex X).X q)) :=
  (U Y).map ((Sheaf.CochainPullback.deRhamSheafDirectImage j).f q)

private theorem openUnderlying_read (r q : ℕ) (hq : r ≤ q) :
    (u j r).hom.f (q : ℤ) ≫ (P (f j)).map (R r q hq X) = R r q hq Y ≫ h j q := by
  exact (Functor.map_comp (U Y) _ _).symm.trans
    ((congrArg (U Y).map (algebraicTruncationOpenDirectMap_term_read j r q hq)).trans
      (Functor.map_comp (U Y) _ _))

private theorem holomorphicUnderlying_read (r q : ℕ) (hq : r ≤ q) :
    (v (X := X) r).hom.f (q : ℤ) ≫ (P a).map (t (X := X) q) = R r q hq X ≫ c₀ X q := by
  let F := U X
  let Q := direct (Analytification.Base.analytificationMap X)
  let b := (algebraicTruncationHolomorphicDirectMap X r).hom.f (q : ℤ)
  let s := (nativeHolomorphicDegreeRead X q).hom
  let t₀ := (algebraicTruncationRetainedIso X r q hq).hom
  let z := (Algebraic.HolomorphicSheafMap.algebraicToHolomorphicSheafMap X).f q
  have hEq := algebraicTruncationHolomorphicDirectMap_term_read X r q hq
  change F.map b ≫ F.map (Q.map s) = F.map t₀ ≫ F.map z
  exact (F.map_comp b (Q.map s)).symm.trans
    ((congrArg F.map hEq).trans (F.map_comp t₀ z))

private theorem combineDegreeRead {C D E : Type*} [Category C] [Category D] [Category E]
    {P : C ⥤ D} {Q : D ⥤ E} {S : C ⥤ E} (ε : P ⋙ Q ≅ S)
    {A M : E} {B L : D} {T U : C}
    (u : A ⟶ Q.obj B) (v : B ⟶ P.obj T) (r : T ⟶ U)
    (α : A ⟶ M) (β : M ⟶ Q.obj L) (γ : B ⟶ L) (ζ : L ⟶ P.obj U)
    (hu : u ≫ Q.map γ = α ≫ β) (hv : v ≫ P.map r = γ ≫ ζ) :
    (u ≫ Q.map v ≫ ε.hom.app T) ≫ S.map r =
    α ≫ β ≫ Q.map ζ ≫ ε.hom.app U := by
  simp only [Category.assoc,← ε.hom.naturality]
  change u ≫ Q.map v ≫ Q.map (P.map r) ≫ ε.hom.app U = _
  rw [← Q.map_comp_assoc,hv,Q.map_comp_assoc,← Category.assoc u (Q.map γ),hu,Category.assoc]

private theorem combineExteriorRead {C D E : Type*} [Category C] [Category D] [Category E]
    {P : C ⥤ D} {Q : D ⥤ E} {S : C ⥤ E} (ε : P ⋙ Q ≅ S)
    {A B : E} {U L : D} {T : C} {m : A ⟶ B} {b : B ⟶ Q.obj U}
    {d : U ⟶ P.obj T} {u : A ⟶ Q.obj L} {s : L ⟶ U} {v : L ⟶ P.obj T}
    (hm : m ≫ b = u ≫ Q.map s) (hs : s ≫ d = v) :
    m ≫ b ≫ Q.map d ≫ ε.hom.app T = u ≫ Q.map v ≫ ε.hom.app T := by
  rw [← Category.assoc m b,hm,Category.assoc,← Q.map_comp_assoc,hs]

private theorem precomposeIsoInverse {C : Type*} [Category C] {A B D : C} (e : A ≅ B)
    {u : B ⟶ D} {v : A ⟶ D} (h : e.hom ≫ u = v) : u = e.inv ≫ v :=
  (e.inv_hom_id_assoc u).symm.trans (congrArg (e.inv ≫ ·) h)

theorem algebraicOrdinaryOpenAnalyticDegree (r q : ℕ) (hq : r ≤ q) :
    (additiveCochainPushforwardComp a (f j) (u j r) (v (X := X) r)).hom.f (q : ℤ) ≫
      (P (a ≫ f j)).map (t (X := X) q) =
    R r q hq Y ≫ (e Y q).inv ≫ ordinaryAnalyticDirectCoefficient j q := by
  let e₀ := (e Y q).hom
  let χ := additivePushforwardComposition a (f j)
  have hs := combineDegreeRead χ ((u j r).hom.f (q : ℤ)) ((v (X := X) r).hom.f (q : ℤ))
    (t (X := X) q) (R r q hq Y) (h j q) (R r q hq X) (c₀ X q)
    (openUnderlying_read j r q hq) (holomorphicUnderlying_read (X := X) r q hq)
  have he := combineExteriorRead χ (m := e₀) (b := h j q) (d := c₀ X q)
    (s := (e X q).hom) (v := ordinaryAnalyticExteriorUnit X q)
    (exteriorModuleSheafToPushforward_forget j q) (ordinaryAnalyticFormUnit_forget X q).symm
  have hFinal :=
    he.trans (ordinaryAnalyticDirectCoefficient_from_unit j q)
  exact hs.trans (congrArg (R r q hq Y ≫ ·) (precomposeIsoInverse (e Y q) hFinal))

#print axioms algebraicOrdinaryOpenAnalyticDegree

end
end MumfordUpstream.AlgebraicTruncationDerivedOpen

