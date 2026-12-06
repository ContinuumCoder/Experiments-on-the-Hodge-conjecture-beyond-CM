import MumfordUpstream.DerivedExactCoefficientGlobalSquare
import MumfordUpstream.DerivedExactCohomologyFunctor

/-! Exact change of coefficients reads the same global cohomology class
on the original bounded-below cochain model. -/

namespace MumfordUpstream.DerivedCoefficientGlobalReadout

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedExactCohomologyFunctor
open MumfordUpstream.DerivedExactCohomologyOnComplex
open MumfordUpstream.DerivedExactCoefficientGlobalSquare

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000

variable {C T E B : Type*} [Category C] [Category T] [Category E] [Category B]
  [Abelian C] [Abelian T] [Abelian E] [Abelian B]
  [HasDerivedCategory C] [HasDerivedCategory T] [HasDerivedCategory E] [HasDerivedCategory B]
  [EnoughInjectives C] [EnoughInjectives T] [EnoughInjectives E] [EnoughInjectives B]
  (U : C ⥤ T) (G : C ⥤ E) (A : T ⥤ B) (V : E ⥤ B)
  [U.Additive] [G.Additive] [A.Additive] [V.Additive]
  [U.PreservesInjectiveObjects]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  (ψ : G ⋙ V ≅ U ⋙ A)

private abbrev Q (X : Type*) [Category X] [Abelian X] [HasDerivedCategory X] :=
  DerivedCategory.Plus.Q (C := X)
private abbrev H (X : Type*) [Category X] [Abelian X] [HasDerivedCategory X] :=
  DerivedCategory.Plus.homologyFunctor X
private abbrev P {X Y : Type*} [Category X] [Category Y] [Abelian X] [Abelian Y]
    (F : X ⥤ Y) [F.Additive] := F.mapCochainComplexPlus
private abbrev D {X Y : Type*} [Category X] [Category Y] [Abelian X] [Abelian Y]
    [HasDerivedCategory X] [HasDerivedCategory Y] [EnoughInjectives X] (F : X ⥤ Y) [F.Additive] :=
  F.rightDerivedFunctorPlus
private abbrev unit {X Y : Type*} [Category X] [Category Y] [Abelian X] [Abelian Y]
    [HasDerivedCategory X] [HasDerivedCategory Y] [EnoughInjectives X] (F : X ⥤ Y) [F.Additive] :=
  F.rightDerivedFunctorPlusUnit

def exactGlobalReadout (K : CochainComplex.Plus C) (n : ℤ) :
    V.obj ((H E n).obj ((D G).obj ((Q C).obj K))) ≅
      (H B n).obj ((D A).obj ((Q T).obj ((P U).obj K))) :=
  ((derivedExactCohomologyNatIso V n).app ((D G).obj ((Q C).obj K))).symm ≪≫
    (H B n).mapIso ((derivedExactCoefficientGammaIso U G A V ψ).app _ ≪≫
      (D A).mapIso (@asIso _ _ _ _ ((unit U).app K) (isIso_rightDerivedUnit_of_exact U K)).symm)

theorem exactGlobalReadout_natural {K L : CochainComplex.Plus C} (f : K ⟶ L) (n : ℤ) :
    V.map ((H E n).map ((D G).map ((Q C).map f))) ≫ (exactGlobalReadout U G A V ψ L n).hom =
      (exactGlobalReadout U G A V ψ K n).hom ≫ (H B n).map ((D A).map ((Q T).map ((P U).map f))) := by
  let Z := Q C
  let T₀ := Q T
  let h := H B n
  let w := (derivedExactCohomologyNatIso V n).inv
  let b := (derivedExactCoefficientGammaIso U G A V ψ).hom
  let j (K₀ : CochainComplex.Plus C) :=
    @asIso _ _ _ _ ((unit U).app K₀) (isIso_rightDerivedUnit_of_exact U K₀)
  have hj : (D U).map (Z.map f) ≫ (j L).inv = (j K).inv ≫ T₀.map ((P U).map f) := by
    apply (cancel_epi (j K).hom).mp
    have hn : T₀.map ((P U).map f) ≫ (j L).hom = (j K).hom ≫ (D U).map (Z.map f) :=
      (unit U).naturality f
    rw [← Category.assoc, ← hn, Category.assoc, (j L).hom_inv_id, (j K).hom_inv_id_assoc]
    exact Category.comp_id _
  have h₁ : (D V).map ((D G).map (Z.map f)) ≫ b.app (Z.obj L) =
      b.app (Z.obj K) ≫ (D A).map ((D U).map (Z.map f)) := b.naturality (Z.map f)
  have h₂ : V.map ((H E n).map ((D G).map (Z.map f))) ≫ w.app ((D G).obj (Z.obj L)) =
      w.app ((D G).obj (Z.obj K)) ≫ h.map ((D V).map ((D G).map (Z.map f))) :=
    w.naturality ((D G).map (Z.map f))
  have h₃ : (D V).map ((D G).map (Z.map f)) ≫ b.app (Z.obj L) ≫ (D A).map (j L).inv =
      b.app (Z.obj K) ≫ (D A).map (j K).inv ≫ (D A).map (T₀.map ((P U).map f)) := by
    rw [← Category.assoc,h₁,Category.assoc,← (D A).map_comp, hj,(D A).map_comp]
  change V.map ((H E n).map ((D G).map (Z.map f))) ≫
    (w.app ((D G).obj (Z.obj L)) ≫ h.map (b.app (Z.obj L) ≫ (D A).map (j L).inv)) =
    (w.app ((D G).obj (Z.obj K)) ≫ h.map (b.app (Z.obj K) ≫ (D A).map (j K).inv)) ≫
      h.map ((D A).map (T₀.map ((P U).map f)))
  rw [← Category.assoc,h₂]
  simp only [Category.assoc,← h.map_comp,h₃]

theorem exactGlobalReadout_unit (K : CochainComplex.Plus C) (n : ℤ) :
    let W := (P G).obj K
    let W₀ := (P A).obj ((P U).obj K)
    let e := (mapCochainComplexPlusCompNatIso G V ψ).app K
    V.map ((H E n).map ((unit G).app K)) ≫ (exactGlobalReadout U G A V ψ K n).hom =
      V.map ((DerivedCategory.homologyFunctorFactors E n).hom.app W.obj) ≫
        ((W.obj.sc n).mapHomologyIso V).inv ≫ homologyMap e.hom.hom n ≫
        (DerivedCategory.homologyFunctorFactors B n).inv.app W₀.obj ≫
        (H B n).map ((unit A).app ((P U).obj K)) := by
  dsimp only
  let W := (P G).obj K
  let W₀ := (P A).obj ((P U).obj K)
  let W' := (P V).obj W
  let e := (mapCochainComplexPlusCompNatIso G V ψ).app K
  let u := @asIso _ _ _ _ ((unit V).app W) (isIso_rightDerivedUnit_of_exact V W)
  let v := @asIso _ _ _ _ ((unit U).app K) (isIso_rightDerivedUnit_of_exact U K)
  let τ := (unit G).app K
  let s := (unit A).app ((P U).obj K)
  let γ := (derivedExactCoefficientGammaIso U G A V ψ).app ((Q C).obj K)
  let E₀ := derivedExactCohomologyNatIso V n
  let I := H B n
  let f := DerivedCategory.homologyFunctorFactors B n
  let p := (W.obj.sc n).mapHomologyIso V
  let z := (DerivedCategory.homologyFunctorFactors E n).app W.obj
  have h := derivedExactCoefficientGammaIso_unit U G A V ψ K
  have hγ : (D V).map τ ≫ γ.hom ≫ (D A).map v.inv = u.inv ≫ (Q B).map e.hom ≫ s := by
    apply (cancel_epi u.hom).mp
    calc
      _ = (u.hom ≫ (D V).map τ ≫ γ.hom) ≫ (D A).map v.inv := by simp only [Category.assoc]
      _ = ((Q B).map e.hom ≫ s ≫ (D A).map v.hom) ≫ (D A).map v.inv := congrArg (· ≫ _) h
      _ = _ := by
        have hv : (D A).map v.hom ≫ (D A).map v.inv = 𝟙 _ := ((D A).mapIso v).hom_inv_id
        rw [Category.assoc, Category.assoc, hv]
        exact (congrArg ((Q B).map e.hom ≫ ·) (Category.comp_id s)).trans
          (u.hom_inv_id_assoc ((Q B).map e.hom ≫ s)).symm
  have hE : E₀.inv.app ((Q E).obj W) =
      V.map z.hom ≫ p.inv ≫ f.inv.app W'.obj ≫ I.map u.hom := by
    let b := (E₀.app ((Q E).obj W))
    let c := I.mapIso u.symm ≪≫ f.app W'.obj ≪≫ p ≪≫ V.mapIso z.symm
    have hb : b.hom = c.hom := by
      calc
        _ = (I.map u.inv ≫ (f.app W'.obj).hom ≫ p.hom) ≫ V.map z.inv :=
          derivedExactCohomologyNatIso_hom_app_complex V W n
        _ = _ := Category.assoc _ _ _ |>.trans (congrArg (I.map u.inv ≫ ·) (Category.assoc _ _ _))
    change b.inv = _
    rw [show b = c from Iso.ext hb]
    simp only [c,Iso.trans_inv,Iso.symm_inv,Functor.mapIso_inv,Iso.app_inv,Category.assoc]
  have hf := f.inv.naturality e.hom.hom
  change V.map ((H E n).map τ) ≫ E₀.inv.app _ ≫ I.map (γ.hom ≫ (D A).map v.inv) = _
  have hn : V.map ((H E n).map τ) ≫ E₀.inv.app ((D G).obj ((Q C).obj K)) =
      E₀.inv.app ((Q E).obj W) ≫ I.map ((D V).map τ) := E₀.inv.naturality τ
  let t := γ.hom ≫ (D A).map v.inv
  have hn' :
      V.map ((H E n).map τ) ≫ E₀.inv.app ((D G).obj ((Q C).obj K)) ≫ I.map t =
        E₀.inv.app ((Q E).obj W) ≫ I.map (u.inv ≫ (Q B).map e.hom ≫ s) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ I.map t) hn).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (E₀.inv.app ((Q E).obj W) ≫ ·) (I.map_comp ((D V).map τ) t).symm).trans
            (congrArg (fun m => E₀.inv.app ((Q E).obj W) ≫ I.map m) hγ))))
  refine hn'.trans ?_
  have hcompose : I.map u.hom ≫ I.map (u.inv ≫ (Q B).map e.hom ≫ s) =
      I.map ((Q B).map e.hom ≫ s) := by rw [← I.map_comp, u.hom_inv_id_assoc]
  have hF : f.inv.app W'.obj ≫ I.map ((Q B).map e.hom) =
      homologyMap e.hom.hom n ≫ f.inv.app W₀.obj := hf.symm
  calc
    _ = (V.map z.hom ≫ p.inv ≫ f.inv.app W'.obj ≫ I.map u.hom) ≫
        I.map (u.inv ≫ (Q B).map e.hom ≫ s) := congrArg (· ≫ _) hE
    _ = V.map z.hom ≫ p.inv ≫ (f.inv.app W'.obj ≫ I.map ((Q B).map e.hom)) ≫ I.map s := by
      calc
        _ = V.map z.hom ≫ p.inv ≫ f.inv.app W'.obj ≫
            (I.map u.hom ≫ I.map (u.inv ≫ (Q B).map e.hom ≫ s)) := by simp only [Category.assoc]
        _ = _ := by rw [hcompose, I.map_comp, Category.assoc]
    _ = _ := by rw [hF, Category.assoc]; rfl

#print axioms exactGlobalReadout_unit
#print axioms exactGlobalReadout_natural

end
end MumfordUpstream.DerivedCoefficientGlobalReadout
