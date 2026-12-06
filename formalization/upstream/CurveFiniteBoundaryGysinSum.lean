import MumfordUpstream.CurveCompactBoundaryLift
import MumfordUpstream.CurveParabolicFiniteLift

/-! Correcting a parabolic first Leray class by compact divisors. The
source complexes already carry their Gysin shifts. -/

namespace MumfordUpstream.CurveFiniteBoundaryGysinSum

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveSheafLifting
open Mumford.CurveLerayShift Mumford.RationalLerayEdgeNaturality
open MumfordUpstream.CurveCompactBoundaryLift MumfordUpstream.CurveCompactParabolicLeray
open MumfordUpstream.CurveCoverCompactImage MumfordUpstream.CurveParabolicFiniteLift

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000

private abbrev Q := ModuleCat.{0} ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : HasFiniteBiproducts (RationalSheaves S) :=
  HasFiniteBiproducts.of_hasFiniteProducts
local instance {S B : TopCat.{0}} (j : S ⟶ B) : (rationalSheafPushforward j).Additive where map_add := rfl

private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev h (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S)
private abbrev stalk {S : TopCat.{0}} (x : S) := TopCat.Sheaf.forget Q S ⋙ TopCat.Presheaf.stalkFunctor Q x
private abbrev low {S : TopCat.{0}} (q : ℤ) (K : D S) := ((t S).truncLT (q + 1)).obj K

/-- A finite set of boundary points permits each residual coefficient
lift to be realized by a compact class. Applying the Gysin maps to
these compact classes accounts for the original open class. -/
theorem exists_compactGysinSum_of_finite_boundary
    {S B : TopCat.{0}} [T1Space B] (j : S ⟶ B)
    (G : RationalSheaves B ⥤ RationalSheaves S) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (adj : G ⊣ rationalSheafPushforward j) (ha : IsIso adj.counit)
    (q : ℤ) {L : D S} {F : RationalSheaves S} (a : (h S q).obj L ⟶ F)
    (σ : F ⟶ (h S q).obj L) (hσ : σ ≫ a = 𝟙 F)
    (T : Set B) (hT : T.Finite) (hOpen : ∀ p ∉ T, ∃ x : S, j x = p)
    (hStalk : ∀ x : S, stalk (j x) ≅ G ⋙ stalk x)
    {I : Type} [Fintype I] (P : I → D B) (K : I → D S)
    (e : ∀ i, G.rightDerivedFunctorPlus.obj (P i) ≅ K i)
    (hTail : ∀ i, IsZero ((H B (q + 2)).obj (((t B).truncLT q).obj (low q (low q (P i))))))
    (u : ∀ i, K i ⟶ L) (b : ∀ i, (h S q).obj (K i) ⟶ kernel a)
    (hb : ∀ i, b i ≫ kernel.ι a = (h S q).map (u i))
    (r : kernel a ⟶ ⨁ (fun i => (h S q).obj (K i))) (hr : r ≫ biproduct.desc b = 𝟙 _)
    (hAff : IsIso ((firstStepToDegreeOne S q).app L))
    (w : (H S (q + 1)).obj (low q L))
    (hw : (firstStepToDegreeOne S q).app L w ∈ parabolicImage j ((h S q).obj L))
    (hw₀ : sheafCohomologyMap a 1 ((firstStepToDegreeOne S q).app L w) = 0) :
    ∃ z : ∀ i, (H B (q + 1)).obj (P i),
      firstStepInclusion L (q + 1) w =
        ∑ i, (H S (q + 1)).map (u i) (derivedRestriction j G adj (q + 1) (e i).hom (z i)) := by
  classical
  let d := (firstStepToDegreeOne S q).app L
  let g := firstStepInclusion L (q + 1)
  let A := H S (q + 1)
  let R := (t S).truncLT (q + 1)
  obtain ⟨y, hy, hySum⟩ := exists_parabolicFiniteDivisorLift j a σ hσ
    (fun i => (h S q).obj (K i)) b r hr (d w) hw hw₀
  have hD (i : I) := compactLeray_lifts_coefficient_of_finite_open_boundary j G adj q ha (e i)
    T hT hOpen hStalk (hTail i) (y i) (hy i)
  choose z v hz hv using hD
  let w' (i : I) := A.map (R.map (u i)) (v i)
  have hCoefficient (i : I) : d (w' i) = sheafCohomologyMap (b i ≫ kernel.ι a) 1 (y i) := by
    have hNat := ConcreteCategory.congr_hom (firstStepToDegreeOne_natural q (u i)) (v i)
    change d (w' i) = sheafCohomologyMap ((h S q).map (u i)) 1
      ((firstStepToDegreeOne S q).app (K i) (v i)) at hNat
    rw [hNat, hv, hb]
  have hEq : w = ∑ i, w' i := by
    apply (ConcreteCategory.bijective_of_isIso d).injective
    change d w = d.hom (∑ i, w' i)
    rw [map_sum]
    change d w = ∑ i, d (w' i)
    simpa only [hCoefficient] using hySum.symm
  have hImage (i : I) : g (w' i) =
      A.map (u i) (derivedRestriction j G adj (q + 1) (e i).hom (z i)) := by
    have hNat := congrArg A.map (((t S).truncLTι (q + 1)).naturality (u i))
    simp only [Functor.map_comp] at hNat
    have hApply := ConcreteCategory.congr_hom hNat (v i)
    change g (w' i) = A.map (u i) (firstStepInclusion (K i) (q + 1) (v i)) at hApply
    rw [hApply, ← hz i]
  refine ⟨z, ?_⟩
  change g w = _
  rw [hEq]
  change g.hom (∑ i, w' i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => hImage i)

#print axioms exists_compactGysinSum_of_finite_boundary

end
end MumfordUpstream.CurveFiniteBoundaryGysinSum
