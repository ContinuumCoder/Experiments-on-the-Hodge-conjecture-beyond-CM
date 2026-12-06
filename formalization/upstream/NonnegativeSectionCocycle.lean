import OAI.AlgebraicGeometry.Comparison.Betti.CochainClasses
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Identifying the normalized cohomology class of a section in a
nonnegative injective resolution and its integer-indexed extension. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open CochainClasses.Homology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {R : Type*} [Ring R]
private abbrev C (R : Type*) [Ring R] := ModuleCat R
private abbrev E := ComplexShape.embeddingUpIntGE 0

theorem liftCycles_homologyMap {D : Type*} [Category D] [Abelian D]
    {K L : CochainComplex D ℤ} {A : D} (f : K ⟶ L) (n : ℤ)
    (z : A ⟶ K.X n) (hz : z ≫ K.d n (n+1) = 0) :
    K.liftCycles z (n+1) (by simp) hz ≫ K.homologyπ n ≫ homologyMap f n =
      L.liftCycles (z ≫ f.f n) (n+1) (by simp)
        (by rw [Category.assoc,f.comm,← Category.assoc,hz,zero_comp]) ≫ L.homologyπ n := by
  rw [homologyπ_naturality,← Category.assoc]
  congr 1
  apply (cancel_mono (L.iCycles n)).mp
  rw [Category.assoc,cyclesMap_i,← Category.assoc,liftCycles_i,liftCycles_i]

theorem cochainClass_eq_liftCycles {A : C R} (K : CochainComplex (C R) ℕ) (n : ℕ)
    (z : A ⟶ K.X n) (hz : z ≫ K.d n (n+1) = 0) (a : A) :
    (K.liftCycles z (n+1) (by simp) hz ≫ K.homologyπ n) a =
      cochainClass K n (z a) (by exact ConcreteCategory.congr_hom hz a) := by
  let S := K.sc' (n-1) n (n+1)
  let c := adjacentHomologyIso K n
  let j := K.cyclesIsoSc' (n-1) n (n+1) (by cases n <;> simp) (CochainComplex.next ℕ n)
  let l := K.liftCycles z (n+1) (by simp) hz
  let w := Module.HomologyClasses.cycle S (z a) (ConcreteCategory.congr_hom hz a)
  have hw : j.hom (l a) = w := by
    apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
    rw [Module.HomologyClasses.cycle_i]
    have hπ : j.hom ≫ S.iCycles = K.iCycles n := by
      exact cyclesIsoSc'_hom_iCycles _ _ _ _ _ _
    have h := ConcreteCategory.congr_hom (congrArg (l ≫ ·) hπ) a
    rw [K.liftCycles_i] at h
    exact h
  have hc : K.homologyπ n ≫ c.hom = j.hom ≫ S.homologyπ := by
    exact π_homologyIsoSc'_hom _ _ _ _ _ _
  apply (ConcreteCategory.bijective_of_isIso c.hom).injective
  have h := ConcreteCategory.congr_hom (congrArg (l ≫ ·) hc) a
  change c.hom ((l ≫ K.homologyπ n) a) = S.homologyπ (j.hom (l a)) at h
  rw [h,hw]
  exact (congrArg (fun v => v (S.homologyπ w)) c.inv_hom_id).symm

theorem cochainClass_of_extendedSection {A : C R} (K : CochainComplex (C R) ℕ) (n : ℕ)
    (z : A ⟶ (K.extend E).X (n : ℤ))
    (hz : z ≫ (K.extend E).d (n : ℤ) ((n : ℤ)+1) = 0) (a : A) :
    let v := (K.extendXIso E (show E.f n = (n : ℤ) by simp)).hom
    ((K.extend E).liftCycles z ((n : ℤ)+1) (by simp) hz ≫ (K.extend E).homologyπ (n : ℤ) ≫
      (K.extendHomologyIso E (show E.f n = (n : ℤ) by simp)).hom) a =
      cochainClass K n ((z ≫ v) a) (by
        have h₁ : E.f (n+1) = (n : ℤ)+1 := by simp
        have hV := K.extend_d_eq E (show E.f n = (n : ℤ) by simp) h₁
        have h' : (z ≫ v) ≫ K.d n (n+1) = 0 := by
          have h := congrArg (· ≫ (K.extendXIso E h₁).hom) hz
          rw [Category.assoc,hV,zero_comp] at h
          simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using h
        exact ConcreteCategory.congr_hom h' a) := by
  let A₀ := K.extend E
  let e := K.extendXIso E (show E.f n = (n : ℤ) by simp)
  let q := K.extendCyclesIso E (show E.f n = (n : ℤ) by simp)
  let l := A₀.liftCycles z ((n : ℤ)+1) (by simp) hz
  have hn : E.f (n+1) = (n : ℤ)+1 := by simp
  have h' : (z ≫ e.hom) ≫ K.d n (n+1) = 0 := by
    have h := congrArg (· ≫ (K.extendXIso E hn).hom) hz
    rw [Category.assoc,K.extend_d_eq E (show E.f n = (n : ℤ) by simp) hn,zero_comp] at h
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using h
  have hL : l ≫ q.hom = K.liftCycles (z ≫ e.hom) (n+1) (by simp) h' := by
    apply (cancel_mono (K.iCycles n)).mp
    rw [Category.assoc,extendCyclesIso_hom_iCycles,← Category.assoc,liftCycles_i,liftCycles_i]
  change (l ≫ A₀.homologyπ (n : ℤ) ≫ _ ) a = _
  rw [homologyπ_extendHomologyIso_hom,← Category.assoc l,hL]
  exact cochainClass_eq_liftCycles K n (z ≫ e.hom) h' a

#print axioms cochainClass_eq_liftCycles
#print axioms cochainClass_of_extendedSection

end
end MumfordUpstream
