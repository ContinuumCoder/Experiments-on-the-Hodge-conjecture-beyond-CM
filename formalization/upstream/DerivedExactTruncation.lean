import Mumford.DeligneIntersectionNaturality

/-! # Exact coefficient and closed-image functors commute with lower truncation -/

namespace MumfordUpstream.DerivedExactTruncation

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The cohomology object after deriving an exact functor is its ordinary image of cohomology. -/
def exactDerivedCohomologyIso (P : DerivedCategory.Plus C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj P) ≅
      F.obj ((DerivedCategory.Plus.homologyFunctor C n).obj P) := by
  let q := DerivedCategory.Plus.Q (C := C)
  let q' := DerivedCategory.Plus.Q (C := D)
  letI := Localization.essSurj q (CochainComplex.Plus.quasiIso C)
  let J := q.objPreimage P
  let L := F.mapCochainComplexPlus.obj J
  let e := q.objObjPreimageIso P
  have hs := Mumford.DeligneIntersectionComplex.isIso_rightDerivedUnit_of_exact F J
  let f : q'.obj L ≅ F.rightDerivedFunctorPlus.obj P :=
    (@asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app J) hs) ≪≫ F.rightDerivedFunctorPlus.mapIso e
  exact (DerivedCategory.Plus.homologyFunctor D n).mapIso f.symm ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app L.obj ≪≫ (J.obj.sc n).mapHomologyIso F ≪≫
    F.mapIso ((DerivedCategory.homologyFunctorFactors C n).symm.app J.obj ≪≫
      (DerivedCategory.Plus.homologyFunctor C n).mapIso e)

private theorem derivedExact_isLE (P : DerivedCategory.Plus C) (n : ℤ) [P.IsLE n] :
    (F.rightDerivedFunctorPlus.obj P).IsLE n := by
  let X := F.rightDerivedFunctorPlus.obj P
  apply (X.isLE_ι_obj_iff n).1
  apply (DerivedCategory.isLE_iff _ _).2
  intro i hi
  exact (exactDerivedCohomologyIso F P i).isZero_iff.mpr
    (F.map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE P n i hi))

private theorem derivedExact_isGE (P : DerivedCategory.Plus C) (n : ℤ) [P.IsGE n] :
    (F.rightDerivedFunctorPlus.obj P).IsGE n := by
  let X := F.rightDerivedFunctorPlus.obj P
  apply (X.isGE_ι_obj_iff n).1
  apply (DerivedCategory.isGE_iff _ _).2
  intro i hi
  exact (exactDerivedCohomologyIso F P i).isZero_iff.mpr
    (F.map_isZero (DerivedCategory.Plus.isZero_homology_of_isGE P n i hi))

private abbrev tC := DerivedCategory.Plus.TStructure.t (C := C)
private abbrev tD := DerivedCategory.Plus.TStructure.t (C := D)

/-- A distinguished triangle with the two truncation bounds identifies its first
term with the lower truncation of its middle term. -/
def lowerTruncationOfDistinguished (T : Triangle (DerivedCategory.Plus D)) (n : ℤ)
    (hT : T ∈ distTriang _) [T.obj₁.IsLE n] [T.obj₃.IsGE (n + 1)] :
    T.obj₁ ≅ ((tD (D := D)).truncLE n).obj T.obj₂ := by
  let t := tD (D := D)
  let a := asIso ((t.truncLEι n).app T.obj₁)
  let s := shiftFunctor (DerivedCategory.Plus D) (1 : ℤ)
  let f := T.mor₁
  let β := s.map a.inv
  let L := Triangle.mk (a.hom ≫ f) T.mor₂ (T.mor₃ ≫ β)
  have e : L ≅ T := Triangle.isoMk _ _ a (Iso.refl _) (Iso.refl _)
    (by simp [L, f]) (by simp [L]) (by simp [L, β])
  have hL : L ∈ distTriang _ := isomorphic_distinguished _ hT _ e
  have hIso : IsIso ((t.truncLE n).map f) := (t.isIso_truncLE_map_iff f n (n + 1) rfl).2
    ⟨T.obj₃, T.mor₂, T.mor₃ ≫ β, hL, inferInstance⟩
  exact a.symm ≪≫ (@asIso _ _ _ _ ((t.truncLE n).map f) hIso)

/-- Deriving an exact functor commutes with lower truncation. The isomorphism
comes from the image of the distinguished truncation triangle. -/
def rightDerivedExactTruncLEIso (P : DerivedCategory.Plus C) (n : ℤ) :
    F.rightDerivedFunctorPlus.obj (((tC (C := C)).truncLE n).obj P) ≅
      ((tD (D := D)).truncLE n).obj (F.rightDerivedFunctorPlus.obj P) := by
  let R := F.rightDerivedFunctorPlus
  let T := ((tC (C := C)).triangleLEGT n).obj P
  let T' := R.mapTriangle.obj T
  have hT : T' ∈ distTriang _ := R.map_distinguished _ ((tC (C := C)).triangleLEGT_distinguished n P)
  let : T'.obj₁.IsLE n := derivedExact_isLE F (((tC (C := C)).truncLE n).obj P) n
  let : T'.obj₃.IsGE (n + 1) := derivedExact_isGE F (((tC (C := C)).truncGT n).obj P) (n + 1)
  exact lowerTruncationOfDistinguished T' n hT

/-- Shifting a lower truncation changes its bound by the opposite shift. -/
def lowerTruncationShiftIso (P : DerivedCategory.Plus D) (a l b : ℤ) (h : l + b = a) :
    (((tD (D := D)).truncLE a).obj P)⟦l⟧ ≅ ((tD (D := D)).truncLE b).obj (P⟦l⟧) := by
  let t := tD (D := D)
  let T := (t.triangleLEGT a).obj P
  let T' := (shiftFunctor (Triangle (DerivedCategory.Plus D)) l).obj T
  have hT : T' ∈ distTriang _ := Triangle.shift_distinguished T (t.triangleLEGT_distinguished a P) l
  let : t.IsLE T.obj₁ a := inferInstanceAs (t.IsLE ((t.truncLE a).obj P) a)
  let : t.IsGE T.obj₃ (a + 1) := inferInstanceAs (t.IsGE ((t.truncGT a).obj P) (a + 1))
  let : T'.obj₁.IsLE b := t.isLE_shift T.obj₁ a l b h
  let : T'.obj₃.IsGE (b + 1) := t.isGE_shift T.obj₃ (a + 1) l (b + 1) (by omega)
  exact lowerTruncationOfDistinguished T' b hT

#print axioms rightDerivedExactTruncLEIso
#print axioms lowerTruncationShiftIso

end

end MumfordUpstream.DerivedExactTruncation
