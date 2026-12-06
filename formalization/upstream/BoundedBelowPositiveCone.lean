import MumfordUpstream.BoundedBelowShortExactTriangle
import MumfordUpstream.RelativeConeAdditiveFunctor

/-! The positive cone comparison descends to the actual bounded-below
category, making its derived sections unit available. -/

namespace MumfordUpstream.BoundedBelowShortExactTriangle

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.mappingCone
open OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

private abbrev U := CochainComplex.Plus.ι A
private abbrev I := DerivedCategory.Plus.ι (C := A)
private abbrev Q := DerivedCategory.Plus.Q (C := A)
private abbrev q := DerivedCategory.Q (C := A)
private abbrev e := DerivedCategory.Plus.QCompιIso A

/-- The canonical cochain cone remains bounded below. -/
def boundedCochainCone {K L : CochainComplex.Plus A} (f : K ⟶ L) : CochainComplex.Plus A := by
  refine ⟨mappingCone f.hom,?_⟩
  obtain ⟨a,ha⟩ := K.property
  obtain ⟨b,hb⟩ := L.property
  refine ⟨min (a-1) b,?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  apply (mappingCone.isZero_X_iff _ _).mpr
  exact ⟨(CochainComplex.isStrictlyGE_iff _ _).mp ha _ (by omega),
    (CochainComplex.isStrictlyGE_iff _ _).mp hb _ (by omega)⟩

variable (S : ShortComplex (CochainComplex.Plus A))

def positiveConeInclusion : S.X₃ ⟶ boundedCochainCone S.g := ⟨inr S.g.hom⟩

def positiveConeSupport : S.X₁⟦(1 : ℤ)⟧ ⟶ boundedCochainCone S.g :=
  ⟨((U (A := A)).commShiftIso (1 : ℤ)).hom.app S.X₁ ≫ shiftedLiftShortComplex (S.map U)⟩

/-- The actual connecting morphism is the positive inclusion into the
bounded-below cone, with the shifted supported side fixed by the unit. -/
theorem triangleConnecting_toPositiveConePlus (hS : (S.map U).ShortExact) :
    (triangle S hS).mor₃ ≫ ((Q (A := A)).commShiftIso (1 : ℤ)).inv.app S.X₁ ≫
      (Q (A := A)).map (positiveConeSupport S) = (Q (A := A)).map (positiveConeInclusion S) := by
  let C := boundedCochainCone S.g
  let E := e (A := A)
  let a := ((I (A := A)).commShiftIso (1 : ℤ)).hom.app ((Q (A := A)).obj S.X₁)
  let b := (E.hom.app S.X₁)⟦(1 : ℤ)⟧'
  let c := E.hom.app (S.X₁⟦(1 : ℤ)⟧)
  let ξ := ((U (A := A)).commShiftIso (1 : ℤ)).hom.app S.X₁
  let D := ((q (A := A)).commShiftIso (1 : ℤ)).app S.X₁.obj
  let P := ((I (A := A)).mapIso (((Q (A := A)).commShiftIso (1 : ℤ)).app S.X₁))
  let l := positiveConeSupport S
  let r := positiveConeInclusion S
  have hs : P.hom ≫ a ≫ b = c ≫ (q (A := A)).map ξ ≫ D.hom := by
    have he := NatTrans.shift_app_comm E.hom (1 : ℤ) S.X₁
    rw [Functor.commShiftIso_comp_hom_app,Functor.commShiftIso_comp_hom_app] at he
    change (P.hom ≫ a) ≫ b = c ≫ (q (A := A)).map
      (((U (A := A)).commShiftIso (1 : ℤ)).hom.app S.X₁) ≫ D.hom at he
    exact (Category.assoc _ _ _).symm.trans he
  have hh : P.inv ≫ c ≫ (q (A := A)).map ξ = a ≫ b ≫ D.inv := by
    apply (cancel_epi P.hom).mp
    apply (cancel_mono D.hom).mp
    simp only [Category.assoc,P.hom_inv_id_assoc,D.inv_hom_id]
    exact hs.symm.trans (congrArg (P.hom ≫ a ≫ ·) (Category.comp_id b).symm)
  have hL : (I (A := A)).map ((Q (A := A)).map l) ≫ E.hom.app C =
      c ≫ (q (A := A)).map l.hom := E.hom.naturality l
  have hR : (I (A := A)).map ((Q (A := A)).map r) ≫ E.hom.app C =
      E.hom.app S.X₃ ≫ (q (A := A)).map r.hom := E.hom.naturality r
  apply (I (A := A)).map_injective
  apply (cancel_mono (E.hom.app C)).mp
  simp only [Functor.map_comp,Category.assoc]
  erw [hL,hR,(q (A := A)).map_comp,reassoc_of% hh]
  exact triangleConnecting_toPositiveCone S hS

#print axioms triangleConnecting_toPositiveConePlus

end
end MumfordUpstream.BoundedBelowShortExactTriangle
