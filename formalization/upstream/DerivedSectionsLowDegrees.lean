import Mumford.CurveDerivedPushforward
import Mumford.DeligneIntersectionBoundary
import MumfordUpstream.ShiftedDerivedSingleCohomology

/-! A low-degree derived-sections comparison when the positive
direct-image layers in range vanish. -/

namespace MumfordUpstream.DerivedSectionsLowDegrees

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Mumford.CurveDerivedPushforward Mumford.DeligneIntersectionComplex
open MumfordUpstream.ShiftedDerivedSingleCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]

private theorem lowTriangle_isIso {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    (T : Triangle (DerivedCategory.Plus A)) (hT : T ∈ distTriang _) (n k : ℤ)
    (hk : k ≤ n) [T.obj₃.IsGE (n + 1)] :
    IsIso ((DerivedCategory.Plus.homologyFunctor A k).map T.mor₁) := by
  let t := DerivedCategory.Plus.TStructure.t (C := A)
  have h₀ : T.invRotate.obj₁.IsGE (n + 2) :=
    t.isGE_shift T.obj₃ (n + 1) (-1) (n + 2) (by omega)
  have h₁ : (T.invRotate.obj₁⟦(1 : ℤ)⟧).IsGE (n + 1) :=
    t.isGE_shift T.invRotate.obj₁ (n + 2) 1 (n + 1) (by omega)
  exact homology_second_isIso_of_vanish (DerivedCategory.Plus.homologyFunctor A k)
    T.invRotate (inv_rot_of_distTriang _ hT)
    (DerivedCategory.Plus.isZero_homology_of_isGE _ (n + 2) _ (by omega))
    (DerivedCategory.Plus.isZero_homology_of_isGE _ (n + 1) _ (by omega))

/-- The first (n) positive cohomology objects of a nonnegative complex
may be discarded when they are zero. Derived sections in degree (n)
then come from the ordinary (n)-th derived functor of its degree-zero
cohomology object. -/
def lowDegreeDerivedSectionsIso [EnoughInjectives D] (G : D ⥤ E) [G.Additive]
    (K : DerivedCategory.Plus D) [K.IsGE 0] (n : ℕ)
    (h : ∀ k : ℤ, 0 < k → k ≤ (n : ℤ) →
        IsZero ((DerivedCategory.Plus.homologyFunctor D k).obj K)) :
    (DerivedCategory.Plus.homologyFunctor E n).obj (G.rightDerivedFunctorPlus.obj K) ≅
      (G.rightDerived n).obj ((DerivedCategory.Plus.homologyFunctor D 0).obj K) := by
  let t := DerivedCategory.Plus.TStructure.t (C := D)
  let T := (t.triangleLEGT (n : ℤ)).obj K
  let P := T.obj₁
  have hT : T ∈ distTriang _ := t.triangleLEGT_distinguished _ _
  have : T.obj₃.IsGE ((n : ℤ) + 1) := inferInstanceAs
    (((t.truncGT (n : ℤ)).obj K).IsGE ((n : ℤ) + 1))
  have hi (k : ℤ) (hk : k ≤ (n : ℤ)) :
      IsIso ((DerivedCategory.Plus.homologyFunctor D k).map T.mor₁) :=
    lowTriangle_isIso T hT n k hk
  let : P.IsGE 0 := by
    apply (P.isGE_ι_obj_iff 0).mp
    apply (DerivedCategory.isGE_iff _ 0).2
    intro k hk
    change IsZero ((DerivedCategory.Plus.homologyFunctor D k).obj P)
    let : IsIso ((DerivedCategory.Plus.homologyFunctor D k).map T.mor₁) := hi k (by omega)
    exact (DerivedCategory.Plus.isZero_homology_of_isGE K 0 k hk).of_iso
      (asIso ((DerivedCategory.Plus.homologyFunctor D k).map T.mor₁))
  let : P.IsLE 0 := by
    apply (P.isLE_ι_obj_iff 0).mp
    apply (DerivedCategory.isLE_iff _ 0).2
    intro k hk
    change IsZero ((DerivedCategory.Plus.homologyFunctor D k).obj P)
    by_cases hkn : k ≤ (n : ℤ)
    · let : IsIso ((DerivedCategory.Plus.homologyFunctor D k).map T.mor₁) := hi k hkn
      exact (h k hk hkn).of_iso (asIso ((DerivedCategory.Plus.homologyFunctor D k).map T.mor₁))
    · let : P.IsLE (n : ℤ) := inferInstanceAs (((t.truncLE (n : ℤ)).obj K).IsLE (n : ℤ))
      exact DerivedCategory.Plus.isZero_homology_of_isLE P n k (by omega)
  let H := DerivedCategory.Plus.homologyFunctor E n
  let U := G.rightDerivedFunctorPlus.mapTriangle.obj T
  have hU : U ∈ distTriang _ := G.rightDerivedFunctorPlus.map_distinguished _ hT
  let : U.obj₃.IsGE ((n : ℤ) + 1) :=
    rightDerivedFunctorPlus_isGE_of_isGE G T.obj₃ ((n : ℤ) + 1)
  let : IsIso (H.map U.mor₁) := lowTriangle_isIso U hU n n le_rfl
  let : IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map T.mor₁) := hi 0 (by omega)
  let D₀ := (DerivedCategory.Plus.homologyFunctor D 0).obj K
  let F₀ := DerivedCategory.Plus.singleFunctor D 0
  let e₀ : F₀.obj ((DerivedCategory.Plus.homologyFunctor D 0).obj P) ≅ F₀.obj D₀ :=
    F₀.mapIso (asIso ((DerivedCategory.Plus.homologyFunctor D 0).map T.mor₁))
  let e₁ : H.obj (G.rightDerivedFunctorPlus.obj (F₀.obj D₀)) ≅ (G.rightDerived n).obj D₀ := by
    change ((DerivedCategory.Plus.homologyFunctor E (n : ℤ)).obj
      (G.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor D 0).obj D₀))) ≅
      (G.rightDerived n).obj D₀
    simpa only [zero_add] using shiftedSingleDerivedCohomologyIso G D₀ 0 n
  exact (asIso (H.map U.mor₁)).symm ≪≫
    H.mapIso (G.rightDerivedFunctorPlus.mapIso (singleDegreeIso P 0 ≪≫ e₀)) ≪≫ e₁

/-- If the first (n) positive right derived functors of the first
map vanish on a sheaf, the degree-(n) Leray comparison is an
isomorphism with the underived direct image on the base. -/
def lowDegreeRightDerivedCompositionIso [EnoughInjectives C] [EnoughInjectives D]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] [PreservesFiniteLimits F]
    [F.PreservesInjectiveObjects] (A : C) (n : ℕ)
    (h : ∀ k : ℕ, 0 < k → k ≤ n → IsZero ((F.rightDerived k).obj A)) :
    ((F ⋙ G).rightDerived n).obj A ≅ (G.rightDerived n).obj (F.obj A) := by
  let K := (DerivedCategory.Plus.singleFunctor C 0).obj A
  let P := F.rightDerivedFunctorPlus.obj K
  let H := DerivedCategory.Plus.homologyFunctor E n
  let H₀ := DerivedCategory.Plus.homologyFunctor D 0
  let : K.IsGE 0 := inferInstanceAs (((DerivedCategory.Plus.singleFunctor C 0).obj A).IsGE 0)
  let : P.IsGE 0 := rightDerivedFunctorPlus_isGE_of_isGE F K 0
  have hP (k : ℤ) (hpos : 0 < k) (hle : k ≤ (n : ℤ)) :
      IsZero ((DerivedCategory.Plus.homologyFunctor D k).obj P) := by
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
    have e : (DerivedCategory.Plus.homologyFunctor D (i : ℤ)).obj P ≅ (F.rightDerived i).obj A := by
      simpa only [zero_add, P, K] using shiftedSingleDerivedCohomologyIso F A 0 i
    exact (h i (by exact_mod_cast hpos) (by exact_mod_cast hle)).of_iso e
  have e₀ : H₀.obj P ≅ F.obj A := (Mumford.DerivedSingleUnit.singleLowestSectionsIso F A 0).symm
  have e₁ : H.obj ((F ⋙ G).rightDerivedFunctorPlus.obj K) ≅ ((F ⋙ G).rightDerived n).obj A := by
    simpa only [zero_add, H, K] using shiftedSingleDerivedCohomologyIso (F ⋙ G) A 0 n
  exact e₁.symm ≪≫ H.mapIso ((rightDerivedCompositionIsoOfPreservesInjectives F G).app K) ≪≫
    lowDegreeDerivedSectionsIso G P n hP ≪≫ (G.rightDerived n).mapIso e₀

#print axioms lowDegreeDerivedSectionsIso
#print axioms lowDegreeRightDerivedCompositionIso

end
end MumfordUpstream.DerivedSectionsLowDegrees
