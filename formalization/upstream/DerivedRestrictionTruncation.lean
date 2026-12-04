import MumfordUpstream.DerivedRestrictionAdjunction
import MumfordUpstream.DerivedExactTruncationNaturality

/-! # Restricting the lower derived extension identifies its exact local model -/

namespace MumfordUpstream.DerivedRestrictionTruncation

open CategoryTheory CategoryTheory.Limits
open MumfordUpstream.DerivedRestrictionAdjunction MumfordUpstream.DerivedExactTruncation
open MumfordUpstream.DerivedExactTruncationNaturality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D]
  (G : C ⥤ D) (F : D ⥤ C) [G.Additive] [F.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (adj : G ⊣ F) (h : IsIso adj.counit)

private abbrev RG := G.rightDerivedFunctorPlus
private abbrev RF := F.rightDerivedFunctorPlus
private abbrev tC := DerivedCategory.Plus.TStructure.t (C := C)
private abbrev tD := DerivedCategory.Plus.TStructure.t (C := D)

private def derivedCounitIso (A : DerivedCategory.Plus D) : (RG G).obj ((RF F).obj A) ≅ A :=
  @asIso _ _ _ _ ((exactLeftDerivedAdjunction G F adj).counit.app A)
    (exactLeftDerivedAdjunction_counit_isIso G F adj h A)

/-- The exact restriction of a lower derived direct image recovers the
original lower object by the canonical counit. -/
def restrictLowerDerivedImageIso (n : ℤ) (A : DerivedCategory.Plus D) [A.IsLE n] :
    (RG G).obj ((tC.truncLE n).obj ((RF F).obj A)) ≅ A :=
  rightDerivedExactTruncLEIso G ((RF F).obj A) n ≪≫
    (tD.truncLE n).mapIso (derivedCounitIso G F adj h A) ≪≫ asIso ((tD.truncLEι n).app A)

/-- The restriction of the lower image is its truncation inclusion followed
by the actual derived counit. -/
theorem restrictLowerDerivedImageIso_hom (n : ℤ) (A : DerivedCategory.Plus D) [A.IsLE n] :
    (restrictLowerDerivedImageIso G F adj h n A).hom =
      (RG G).map ((tC.truncLEι n).app ((RF F).obj A)) ≫ (exactLeftDerivedAdjunction G F adj).counit.app A := by
  let c := (exactLeftDerivedAdjunction G F adj).counit.app A
  let b := rightDerivedExactTruncLEIso G ((RF F).obj A) n
  let z := (tD (D := D)).truncLEι n
  have hc : ((tD (D := D)).truncLE n).map c ≫ z.app A = z.app ((RG G).obj ((RF F).obj A)) ≫ c :=
    z.naturality c
  change b.hom ≫ (((tD (D := D)).truncLE n).map c ≫ z.app A) = _
  rw [hc, ← Category.assoc, rightDerivedExactTruncLEIso_hom_comp_ι]

/-- The restriction of the lower derived extension is natural in its lower
local objects, with the specified derived counit. -/
theorem restrictLowerDerivedImageIso_naturality (n : ℤ)
    {A B : DerivedCategory.Plus D} [A.IsLE n] [B.IsLE n] (f : A ⟶ B) :
    (RG G).map ((tC.truncLE n).map ((RF F).map f)) ≫
      (restrictLowerDerivedImageIso G F adj h n B).hom =
    (restrictLowerDerivedImageIso G F adj h n A).hom ≫ f := by
  let P := RG G
  let Q := RF F
  let l := (tC (C := C)).truncLE n
  let s := (tD (D := D)).truncLE n
  let c := (exactLeftDerivedAdjunction G F adj).counit
  let e := rightDerivedExactTruncLEIso G (Q.obj A) n
  let d := rightDerivedExactTruncLEIso G (Q.obj B) n
  have ha : e.inv ≫ P.map (l.map (Q.map f)) = s.map (P.map (Q.map f)) ≫ d.inv :=
    rightDerivedExactTruncLEIso_inv_map_square G (Q.map f) n
  have hb : P.map (l.map (Q.map f)) ≫ d.hom = e.hom ≫ s.map (P.map (Q.map f)) := by
    apply (cancel_epi e.inv).mp
    rw [← Category.assoc, ha, Category.assoc, d.inv_hom_id, Category.comp_id, e.inv_hom_id_assoc]
  have hc : s.map (P.map (Q.map f)) ≫ s.map (c.app B) = s.map (c.app A) ≫ s.map f :=
    (s.map_comp _ _).symm.trans ((congrArg s.map (c.naturality f)).trans (s.map_comp _ _))
  have hd : s.map f ≫ (tD.truncLEι n).app B = (tD.truncLEι n).app A ≫ f :=
    (tD.truncLEι n).naturality f
  change P.map (l.map (Q.map f)) ≫ (d.hom ≫ s.map (c.app B) ≫ (tD.truncLEι n).app B) =
    (e.hom ≫ s.map (c.app A) ≫ (tD.truncLEι n).app A) ≫ f
  calc
    _ = (P.map (l.map (Q.map f)) ≫ d.hom) ≫ s.map (c.app B) ≫ (tD.truncLEι n).app B :=
      (Category.assoc _ _ _).symm
    _ = e.hom ≫ (s.map (P.map (Q.map f)) ≫ s.map (c.app B)) ≫ (tD.truncLEι n).app B := by
      rw [hb]
      simp only [Category.assoc]
    _ = e.hom ≫ s.map (c.app A) ≫ (s.map f ≫ (tD.truncLEι n).app B) := by
      rw [hc]
      simp only [Category.assoc]
    _ = _ := by rw [hd]; simp only [Category.assoc]

#print axioms restrictLowerDerivedImageIso_naturality

end

end MumfordUpstream.DerivedRestrictionTruncation
