import MumfordUpstream.DerivedExactTruncation

/-! # Normalization of exact derived lower truncation by its inclusion -/

namespace MumfordUpstream.DerivedExactTruncationNaturality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MumfordUpstream.DerivedExactTruncation

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev t {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D] :=
  DerivedCategory.Plus.TStructure.t (C := D)

/-- The lower truncation identification of a distinguished triangle
has exactly the original first morphism as its map to the middle term. -/
theorem lowerTruncationOfDistinguished_hom_comp_ι {D : Type*} [Category D]
    [Abelian D] [HasDerivedCategory D]
    (T : Triangle (DerivedCategory.Plus D)) (n : ℤ) (hT : T ∈ distTriang _)
    [T.obj₁.IsLE n] [T.obj₃.IsGE (n + 1)] :
    (lowerTruncationOfDistinguished T n hT).hom ≫ ((t.truncLEι n).app T.obj₂) = T.mor₁ := by
  let a := asIso ((t.truncLEι n).app T.obj₁)
  let b := (t.truncLE n).map T.mor₁
  let c := (t.truncLEι n).app T.obj₂
  let f := T.mor₁
  have h : b ≫ c = a.hom ≫ f := (t.truncLEι n).naturality f
  change (a.inv ≫ b) ≫ c = f
  rw [Category.assoc, h, a.inv_hom_id_assoc]

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Commutation of lower truncation with exact derived direct image is
normalized by the actual lower truncation inclusion. -/
theorem rightDerivedExactTruncLEIso_hom_comp_ι (P : DerivedCategory.Plus C) (n : ℤ) :
    (rightDerivedExactTruncLEIso F P n).hom ≫
      (t.truncLEι n).app (F.rightDerivedFunctorPlus.obj P) =
    F.rightDerivedFunctorPlus.map ((t.truncLEι n).app P) := by
  let R := F.rightDerivedFunctorPlus
  let T := ((t (D := C)).triangleLEGT n).obj P
  let T' := R.mapTriangle.obj T
  let : T.obj₁.IsLE n := inferInstanceAs ((((t (D := C)).truncLE n).obj P).IsLE n)
  let : T.obj₃.IsGE (n + 1) := inferInstanceAs ((((t (D := C)).truncGT n).obj P).IsGE (n + 1))
  have hT : T' ∈ distTriang _ := R.map_distinguished _ ((t (D := C)).triangleLEGT_distinguished n P)
  let : T'.obj₁.IsLE n := by
    apply (T'.obj₁.isLE_ι_obj_iff n).1
    apply (DerivedCategory.isLE_iff _ _).2
    intro k hk
    exact (exactDerivedCohomologyIso F T.obj₁ k).isZero_iff.mpr
      (F.map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE T.obj₁ n k hk))
  let : T'.obj₃.IsGE (n + 1) := by
    apply (T'.obj₃.isGE_ι_obj_iff (n + 1)).1
    apply (DerivedCategory.isGE_iff _ _).2
    intro k hk
    exact (exactDerivedCohomologyIso F T.obj₃ k).isZero_iff.mpr
      (F.map_isZero (DerivedCategory.Plus.isZero_homology_of_isGE T.obj₃ (n + 1) k hk))
  exact lowerTruncationOfDistinguished_hom_comp_ι T' n hT

/-- A geometric comparison to an exact derived image induces the compatible
map on lower truncations, with the same normalization. -/
theorem rightDerivedExactTruncLEIso_inv_map_square
    {P Q : DerivedCategory.Plus C} (a : P ⟶ Q) (n : ℤ) :
    (rightDerivedExactTruncLEIso F P n).inv ≫
      F.rightDerivedFunctorPlus.map ((t.truncLE n).map a) =
    (t.truncLE n).map (F.rightDerivedFunctorPlus.map a) ≫ (rightDerivedExactTruncLEIso F Q n).inv := by
  let R := F.rightDerivedFunctorPlus
  let e := rightDerivedExactTruncLEIso F P n
  let d := rightDerivedExactTruncLEIso F Q n
  have h (K : DerivedCategory.Plus C) :
      (rightDerivedExactTruncLEIso F K n).inv ≫ R.map ((t.truncLEι n).app K) =
        (t.truncLEι n).app (R.obj K) := by
    rw [← rightDerivedExactTruncLEIso_hom_comp_ι F K n, Iso.inv_hom_id_assoc]
  let l := (t (D := C)).truncLE n
  let l' := (t (D := D)).truncLE n
  have hq : d.hom ≫ (t.truncLEι n).app (R.obj Q) = R.map ((t.truncLEι n).app Q) :=
    rightDerivedExactTruncLEIso_hom_comp_ι F Q n
  have hs : (e.inv ≫ R.map (l.map a)) ≫ d.hom = l'.map (R.map a) := by
    apply t.to_truncLE_obj_ext
    calc
      _ = e.inv ≫ R.map (l.map a) ≫ (d.hom ≫ (t.truncLEι n).app (R.obj Q)) := by
        simp only [Category.assoc] <;> rfl
      _ = e.inv ≫ R.map (l.map a) ≫ R.map ((t.truncLEι n).app Q) :=
        congrArg (fun v => e.inv ≫ R.map (l.map a) ≫ v) hq
      _ = e.inv ≫ R.map (l.map a ≫ (t.truncLEι n).app Q) :=
        congrArg (e.inv ≫ ·) (R.map_comp _ _).symm
      _ = e.inv ≫ R.map ((t.truncLEι n).app P ≫ a) := congrArg (e.inv ≫ R.map ·)
        ((t.truncLEι n).naturality a)
      _ = (t.truncLEι n).app (R.obj P) ≫ R.map a := by
        rw [R.map_comp, ← Category.assoc, h P]
      _ = _ := ((t.truncLEι n).naturality (R.map a)).symm
  exact (Iso.eq_comp_inv d).mpr hs

#print axioms rightDerivedExactTruncLEIso_hom_comp_ι
#print axioms rightDerivedExactTruncLEIso_inv_map_square

end

end MumfordUpstream.DerivedExactTruncationNaturality
