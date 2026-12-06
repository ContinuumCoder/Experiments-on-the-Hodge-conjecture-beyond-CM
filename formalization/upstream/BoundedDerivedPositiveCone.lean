import MumfordUpstream.BoundedBelowShortExactTriangle

/-! The positive cone comparison can be used before extending the
derived category or applying any bounded-below derived functor. -/

namespace MumfordUpstream.BoundedBelowShortExactTriangle

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex CochainComplex.mappingCone
open OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
private abbrev I := CochainComplex.Plus.ι C
private abbrev J := DerivedCategory.Plus.ι (C := C)
private abbrev Q := DerivedCategory.Plus.Q (C := C)
private abbrev q := DerivedCategory.Q (C := C)
private abbrev E := DerivedCategory.Plus.QCompιIso C

variable (S : ShortComplex (CochainComplex.Plus C)) (hS : (S.map I).ShortExact)
  (n : ℤ) (hn : (mappingCone S.g.hom).IsStrictlyGE n)

def positiveCone : CochainComplex.Plus C := ⟨mappingCone S.g.hom,⟨n,hn⟩⟩

def positiveConeShiftedKernel : S.X₁⟦(1 : ℤ)⟧ ⟶ positiveCone S n hn :=
  ⟨(I.commShiftIso (1 : ℤ)).hom.app S.X₁ ≫ shiftedLiftShortComplex (S.map I)⟩

def positiveConeInclusion : S.X₃ ⟶ positiveCone S n hn := ⟨inr S.g.hom⟩

/-- The bounded-below connecting arrow, mapped to the positive cone,
is the ordinary inclusion of the complement cochain complex. -/
theorem triangleConnecting_toPositiveConePlus :
    (triangle S hS).mor₃ ≫ (Q.commShiftIso (1 : ℤ)).inv.app S.X₁ ≫
      Q.map (positiveConeShiftedKernel S n hn) = Q.map (positiveConeInclusion S n hn) := by
  let A := S.X₁
  let K := positiveCone S n hn
  let φ := positiveConeShiftedKernel S n hn
  let b := positiveConeInclusion S n hn
  let a := (triangle S hS).mor₃
  let E₀ := E.app A
  let E₁ := E.app (A⟦(1 : ℤ)⟧)
  let α := (Q.commShiftIso (1 : ℤ)).app A
  let β := (J.commShiftIso (1 : ℤ)).app (Q.obj A)
  let γ := q.mapIso ((I.commShiftIso (1 : ℤ)).app A)
  let δ := (q.commShiftIso (1 : ℤ)).app A.obj
  have hShift : J.map α.hom ≫ β.hom ≫ E₀.hom⟦(1 : ℤ)⟧' = E₁.hom ≫ γ.hom ≫ δ.hom := by
    have h := NatTrans.shift_app_comm E.hom (1 : ℤ) A
    simp only [Functor.commShiftIso_comp_hom_app,Category.assoc] at h
    change J.map α.hom ≫ β.hom ≫ E₀.hom⟦(1 : ℤ)⟧' = E₁.hom ≫ γ.hom ≫ δ.hom at h
    exact h
  have hInv : J.map α.inv ≫ E₁.hom ≫ γ.hom = β.hom ≫ E₀.hom⟦(1 : ℤ)⟧' ≫ δ.inv := by
    apply (cancel_epi (J.map α.hom)).mp
    simp only [← Category.assoc]
    rw [← J.map_comp,α.hom_inv_id,J.map_id,Category.id_comp]
    simp only [Category.assoc]
    have h := congrArg (· ≫ δ.inv) hShift
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at h
    exact h.symm
  apply J.map_injective
  apply (cancel_mono (E.hom.app K)).mp
  rw [J.map_comp,J.map_comp,Category.assoc,Category.assoc]
  have hφ : J.map (Q.map φ) ≫ E.hom.app K = E₁.hom ≫ γ.hom ≫ q.map (shiftedLiftShortComplex (S.map I)) := by
    have h := E.hom.naturality φ
    change J.map (Q.map φ) ≫ E.hom.app K = E₁.hom ≫
      q.map (((I.commShiftIso (1 : ℤ)).hom.app A) ≫ shiftedLiftShortComplex (S.map I)) at h
    rw [q.map_comp] at h
    exact h
  have hb : J.map (Q.map b) ≫ E.hom.app K = E.hom.app S.X₃ ≫ q.map (inr S.g.hom) :=
    E.hom.naturality b
  rw [hφ,hb]
  change J.map a ≫ J.map α.inv ≫ E₁.hom ≫ γ.hom ≫ q.map (shiftedLiftShortComplex (S.map I)) = _
  rw [reassoc_of% hInv]
  exact triangleConnecting_toPositiveCone S hS

#print axioms triangleConnecting_toPositiveConePlus

end
end MumfordUpstream.BoundedBelowShortExactTriangle
