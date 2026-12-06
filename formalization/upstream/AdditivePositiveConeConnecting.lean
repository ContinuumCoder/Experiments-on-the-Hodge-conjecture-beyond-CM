import MumfordUpstream.RelativeConeAdditiveFunctor
import OAI.Algebra.Homology.CoconeShortExactNaturality
import Mathlib.Algebra.Homology.ConcreteCategory

/-! The ordinary connecting homomorphism has the positive cone
normalization for integer-indexed cochains of abelian groups. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open CochainComplex CochainComplex.mappingCone
open OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone
open OAI.Algebra.Homology.CoconeShortExactNaturality.CochainComplex.mappingCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000

private abbrev A := AddCommGrpCat.{0}

local instance additiveConnectingSelfForget : HasForget₂ A A := ⟨𝟭 A,rfl⟩
local instance additiveConnectingSelfForgetAdditive : (forget₂ A A).Additive :=
  inferInstanceAs ((𝟭 A).Additive)
local instance additiveConnectingSelfForgetHomology : (forget₂ A A).PreservesHomology :=
  inferInstanceAs ((𝟭 A).PreservesHomology)

/-- The actual map from the complement into the positive cone of the
restriction agrees with the connecting map on the underlying groups. -/
theorem additiveConnecting_eq_positiveCone
    (S : ShortComplex (CochainComplex A ℤ)) (hS : S.ShortExact) (n : ℤ) :
    hS.δ n (n+1) rfl ≫ (shortExactHomologyIsoCone S hS n (n+1) (by omega)).hom =
      homologyMap (inr S.g) n := by
  let C := mappingCone S.g
  let l := shiftedLiftShortComplex S
  let q := (shiftShortComplexFunctorIso A 1 n (n+1) (by omega)).inv.app S.X₁
  let E := shortExactHomologyIsoCone S hS n (n+1) (by omega)
  apply (cancel_epi (S.X₃.homologyπ n)).mp
  apply ConcreteCategory.hom_ext
  intro z
  let x := S.X₃.iCycles n z
  have hx : S.X₃.d n (n+1) x = 0 :=
    ConcreteCategory.congr_hom (S.X₃.iCycles_d n (n+1)) z
  let : Epi S.g := hS.epi_g
  obtain ⟨y,hy⟩ := (AddCommGrpCat.epi_iff_surjective (S.g.f n)).mp inferInstance x
  have hdy : S.g.f (n+1) (S.X₂.d n (n+1) y) = 0 := by
    have hh := ConcreteCategory.congr_hom (S.g.comm n (n+1)).symm y
    change S.g.f (n+1) (S.X₂.d n (n+1) y) = S.X₃.d n (n+1) (S.g.f n y) at hh
    rw [hh,hy,hx]
  let U := HomologicalComplex.eval A (.up ℤ) (n+1)
  have hs := (hS.map_of_exact U).exact
  obtain ⟨a,ha⟩ := (ShortComplex.ab_exact_iff (S.map U)).mp hs (S.X₂.d n (n+1) y) hdy
  change S.f.f (n+1) a = S.X₂.d n (n+1) y at ha
  have h₀ : S.X₁.d (n+1) (n+2) a = 0 :=
    ShortComplex.ShortExact.d_eq_zero_of_f_eq_d_apply hS n (n+1) y a ha (n+2)
  have hn : (ComplexShape.up ℤ).next (n+1) = n+2 :=
    (ComplexShape.up ℤ).next_eq' (by change (n+1)+1 = n+2; omega)
  have hn₀ : (ComplexShape.up ℤ).next n = n+1 := (ComplexShape.up ℤ).next_eq' (by rfl)
  let a₀ := S.X₁.cyclesMk a (n+2) hn h₀
  have hz : S.X₃.cyclesMk x (n+1) hn₀ hx = z := by
    apply (AddCommGrpCat.mono_iff_injective (S.X₃.iCycles n)).mp inferInstance
    exact S.X₃.i_cyclesMk x (n+1) hn₀ hx
  have hd : hS.δ n (n+1) rfl (S.X₃.homologyπ n z) = S.X₁.homologyπ (n+1) a₀ := by
    rw [← hz]
    exact ShortComplex.ShortExact.δ_apply hS n (n+1) rfl x hx y hy a ha (n+2) hn
  let a₁ := ShortComplex.cyclesMap q a₀
  let a₂ := cyclesMap l n a₁
  let z₀ := cyclesMap (inr S.g) n z
  have ha₁ : (S.X₁⟦(1 : ℤ)⟧).iCycles n a₁ =
      (S.X₁.shiftFunctorObjXIso 1 n (n+1) rfl).inv a := by
    have h := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i q) a₀
    have hq : q.τ₂ = (S.X₁.shiftFunctorObjXIso 1 n (n+1) rfl).inv := by
      simp [q,shiftShortComplexFunctorIso,shiftShortComplexFunctor',shiftEval,shiftFunctorObjXIso]
    change _ = q.τ₂ (S.X₁.iCycles (n+1) a₀) at h
    rw [hq] at h
    exact h.trans (congrArg _ (S.X₁.i_cyclesMk a (n+2) hn h₀))
  have hdiff : C.iCycles n (z₀ - a₂) = C.d (n-1) n ((inl S.g).v n (n-1) (by omega) y) := by
    rw [map_sub]
    have hZ := ConcreteCategory.congr_hom (cyclesMap_i (inr S.g) n) z
    have hA := ConcreteCategory.congr_hom (cyclesMap_i l n) a₁
    change C.iCycles n z₀ = (inr S.g).f n x at hZ
    change C.iCycles n a₂ = l.f n ((S.X₁⟦(1 : ℤ)⟧).iCycles n a₁) at hA
    rw [hZ,hA,ha₁]
    have h := ConcreteCategory.congr_hom (inl_v_d S.g n (n-1) (n+1) (by omega) (by omega)) y
    rw [shiftedLiftShortComplex_component]
    change (inr S.g).f n x - (inl S.g).v (n+1) n (by omega)
      (S.f.f (n+1) ((S.X₁.shiftFunctorObjXIso 1 n (n+1) rfl).hom
        ((S.X₁.shiftFunctorObjXIso 1 n (n+1) rfl).inv a))) = _
    rw [Iso.inv_hom_id_apply,ha,← hy]
    exact h.symm
  let y₀ := (inl S.g).v n (n-1) (by omega) y
  have hDiff : z₀ - a₂ = C.toCycles (n-1) n y₀ := by
    apply (AddCommGrpCat.mono_iff_injective (C.iCycles n)).mp inferInstance
    have hh := ConcreteCategory.congr_hom (C.toCycles_i (n-1) n) y₀
    exact hdiff.trans hh.symm
  have hclass : C.homologyπ n z₀ = C.homologyπ n a₂ := by
    apply sub_eq_zero.mp
    rw [← map_sub,hDiff]
    exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (n-1) n) y₀
  change E.hom (hS.δ n (n+1) rfl (S.X₃.homologyπ n z)) =
    homologyMap (inr S.g) n (S.X₃.homologyπ n z)
  rw [hd]
  have hshift : ((ShiftSequence.shiftIso A 1 n (n+1) (by omega)).inv.app S.X₁)
        (S.X₁.homologyπ (n+1) a₀) = (S.X₁⟦(1 : ℤ)⟧).homologyπ n a₁ := by
    rw [ShiftSequence.shiftIso_inv_app]
    exact ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality q) a₀
  change homologyMap l n (((ShiftSequence.shiftIso A 1 n (n+1) (by omega)).inv.app S.X₁)
        (S.X₁.homologyπ (n+1) a₀)) = _
  rw [hshift]
  exact (ConcreteCategory.congr_hom (homologyπ_naturality l n) a₁).trans
    (hclass.symm.trans (ConcreteCategory.congr_hom (homologyπ_naturality (inr S.g) n) z).symm)

#print axioms additiveConnecting_eq_positiveCone

end
end MumfordUpstream.RelativeOpenDeRhamCone
