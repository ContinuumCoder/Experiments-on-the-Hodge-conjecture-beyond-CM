import MumfordUpstream.AlgebraicSheafExtensionReadout

/-! The retained filtered term of the actual algebraic open pullback
is the ordinary exterior sheaf pullback. -/

namespace MumfordUpstream.AlgebraicTruncationDerivedOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.AlgebraicTruncationAnalyticClass MumfordUpstream.ComplexDerivedGlobalRestriction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {X Y : Over complexBase} (j : X ⟶ Y) [IsOpenImmersion j.left]
  [IsIntegral X.left] [IsIntegral Y.left] [Smooth X.hom] [Smooth Y.hom]
  [MetrizableSpace (schemeComplexPoints X)] [MetrizableSpace (schemeComplexPoints Y)]

private abbrev E := ComplexShape.embeddingUpIntGE 0
private theorem emb (q : ℕ) : E.f q = (q : ℤ) := by simp [E,ComplexShape.embeddingUpIntGE]

private abbrev D (X : Over complexBase) := Algebraic.Sheaves.algebraicDeRhamSheafComplex X
private abbrev r₀ (X : Over complexBase) (q : ℕ) := (algebraicSheafIntDegreeRead X q).hom
private abbrev g (X : Over complexBase) (r q : ℕ) := (algebraicTruncationInclusionInt X r).f (q : ℤ)
private abbrev t (X : Over complexBase) (r q : ℕ) (hq : r ≤ q) :=
  (algebraicTruncationRetainedIso X r q hq).hom

private theorem algebraicTruncationInclusion_comp_read (X : Over complexBase) (r q : ℕ) (hq : r ≤ q) :
    g X r q ≫ r₀ X q = t X r q hq := by
  let e := (Analytic.De.algebraicSheafIntExtensionIso X).hom.f (q : ℤ)
  let w := ((D X).extendXIso E (emb q)).hom
  exact (congrArg (g X r q ≫ ·) (algebraicSheafIntExtensionIso_term_read X q).symm).trans
    ((Category.assoc (g X r q) e w).symm.trans (algebraicTruncationInclusionInt_read X r q hq))

private theorem retainedOpenComparison {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B T : C} {A' B' T' : D} (d : A' ⟶ F.obj A) (u : A ⟶ B)
    (v : B ⟶ T) (u' : A' ⟶ B') (v' : B' ⟶ T') (f : B' ⟶ F.obj B) (g : T' ⟶ F.obj T)
    (h₀ : d ≫ F.map u = u' ≫ f) (h₁ : f ≫ F.map v = v' ≫ g) :
    d ≫ F.map (u ≫ v) = (u' ≫ v') ≫ g := by
  rw [F.map_comp,← Category.assoc d (F.map u),h₀,Category.assoc,h₁,Category.assoc]

theorem algebraicTruncationOpenDirectMap_term_read (r q : ℕ) (hq : r ≤ q) :
    (algebraicTruncationOpenDirectMap j r).hom.f (q : ℤ) ≫
      (Algebraic.Sheaves.directImage j).map (t X r q hq) =
    t Y r q hq ≫ (Sheaf.CochainPullback.deRhamSheafDirectImage j).f q := by
  have h₀ := congrArg (fun f => f.f (q : ℤ)) (algebraicTruncationOpenDirectMap_underlying j r)
  have h₁ := algebraicOpenSheafPullbackInt_term_read j q
  let F := Algebraic.Sheaves.directImage j
  let d := (algebraicTruncationOpenDirectMap j r).hom.f (q : ℤ)
  let c := (Sheaf.CochainPullback.deRhamSheafDirectImage j).f q
  have h := retainedOpenComparison F d (g X r q) (r₀ X q) (g Y r q) (r₀ Y q) _ c h₀ h₁
  exact (congrArg (fun a => d ≫ F.map a) (algebraicTruncationInclusion_comp_read X r q hq).symm).trans
    (h.trans (congrArg (· ≫ c) (algebraicTruncationInclusion_comp_read Y r q hq)))

#print axioms algebraicTruncationOpenDirectMap_term_read

end
end MumfordUpstream.AlgebraicTruncationDerivedOpen

