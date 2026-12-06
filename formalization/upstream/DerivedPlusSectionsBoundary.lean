import MumfordUpstream.BoundedBelowPositiveCone
import MumfordUpstream.DerivedCompositeShift
import OAI.Algebra.Homology.DerivedCategoryMapOf

/-! The normalized derived-sections unit preserves the connecting
morphism of a short exact cochain sequence whose sections are exact. -/

namespace MumfordUpstream.BoundedBelowShortExactTriangle

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.mappingCone
open MumfordUpstream.DerivedCompositeShift MumfordUpstream.RelativeOpenDeRhamCone
open OAI.Algebra.Homology.DerivedCategoryMapOf.CochainComplex.mappingCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000

variable {A B : Type*} [Category A] [Abelian A] [Category B] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive]

private abbrev Q (C : Type*) [Category C] [Abelian C] [HasDerivedCategory C] :=
  DerivedCategory.Plus.Q (C := C)
private abbrev M := F.mapCochainComplexPlus
private abbrev R := F.rightDerivedFunctorPlus
private abbrev u := F.rightDerivedFunctorPlusUnit

local instance : (R F).CommShift ℤ := standardRightDerivedCommShift F
local instance plusSectionsMapAdditive : (M F).Additive := by
  constructor
  intro X Y a b
  apply (CochainComplex.Plus.ι B).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  apply F.map_add

local instance plusSectionsMapZero : (M F).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

private theorem invert_shift_square {C : Type*} [Category C] {S T S' T' : C}
    (a : S ≅ T) (b : S' ≅ T') (v : S ⟶ S') (w : T ⟶ T')
    (h : a.hom ≫ w = v ≫ b.hom) : w ≫ b.inv = a.inv ≫ v := by
  apply (cancel_epi a.hom).mp
  rw [← Category.assoc,h,Category.assoc,b.hom_inv_id,Category.comp_id,a.hom_inv_id_assoc]

variable (S : ShortComplex (CochainComplex.Plus A))

private abbrev T := S.map (M F)

private def mappedConeIso :
    (M F).obj (boundedCochainCone S.g) ≅ boundedCochainCone (T F S).g :=
  (CochainComplex.Plus.fullyFaithfulι B).preimageIso (mapHomologicalComplexIso S.g.hom F)

private theorem mappedConeInclusion :
    (M F).map (positiveConeInclusion S) ≫ (mappedConeIso F S).hom = positiveConeInclusion (T F S) := by
  apply (CochainComplex.Plus.ι B).map_injective
  exact map_inr S.g.hom F

private theorem mappedConeSupport :
    (M F).map (positiveConeSupport S) ≫ (mappedConeIso F S).hom =
      ((M F).commShiftIso (1 : ℤ)).hom.app S.X₁ ≫ positiveConeSupport (T F S) := by
  apply (CochainComplex.Plus.ι B).map_injective
  let M₀ := F.mapHomologicalComplex (.up ℤ)
  let I₁ := CochainComplex.Plus.ι A
  let I₂ := CochainComplex.Plus.ι B
  let ξ := (I₁.commShiftIso (1 : ℤ)).hom.app S.X₁
  let υ := (I₂.commShiftIso (1 : ℤ)).hom.app ((M F).obj S.X₁)
  let d := ((M F).commShiftIso (1 : ℤ)).hom.app S.X₁
  let p := (M₀.commShiftIso (1 : ℤ)).hom.app S.X₁.obj
  let l := OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex (S.map I₁)
  let l' := OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex
    ((T F S).map I₂)
  have hcomp := NatTrans.shift_app_comm F.mapCochainComplexPlusCompι.hom (1 : ℤ) S.X₁
  have h : I₂.map d ≫ υ = M₀.map ξ ≫ p := by
    erw [Functor.commShiftIso_comp_hom_app,Functor.commShiftIso_comp_hom_app] at hcomp
    change (I₂.map d ≫ υ) ≫ (𝟙 _)⟦(1 : ℤ)⟧' = 𝟙 _ ≫ M₀.map ξ ≫ p at hcomp
    have hId := (CategoryTheory.shiftFunctor (CochainComplex B ℤ) (1 : ℤ)).map_id
      (I₂.obj ((M F).obj S.X₁))
    erw [hId, Category.id_comp] at hcomp
    exact (Category.comp_id (I₂.map d ≫ υ)).symm.trans hcomp
  have hl : M₀.map l ≫ (mapHomologicalComplexIso S.g.hom F).hom = p ≫ l' :=
    shiftedLiftShortComplex_map_additive F (S.map I₁)
  change M₀.map (ξ ≫ l) ≫ (mapHomologicalComplexIso S.g.hom F).hom = I₂.map d ≫ (υ ≫ l')
  erw [M₀.map_comp,Category.assoc,hl,← reassoc_of% h]

private theorem unitAtShift :
    ((u F).app S.X₁)⟦(1 : ℤ)⟧' ≫
      ((R F).commShiftIso (1 : ℤ)).inv.app ((Q A).obj S.X₁) ≫
      (R F).map (((Q A).commShiftIso (1 : ℤ)).inv.app S.X₁) =
    ((Q B).commShiftIso (1 : ℤ)).inv.app ((M F).obj S.X₁) ≫
      (Q B).map (((M F).commShiftIso (1 : ℤ)).inv.app S.X₁) ≫
      (u F).app (S.X₁⟦(1 : ℤ)⟧) := by
  let a := ((M F) ⋙ Q B).commShiftIso (1 : ℤ) |>.app S.X₁
  let b := (Q A ⋙ R F).commShiftIso (1 : ℤ) |>.app S.X₁
  have h := invert_shift_square a b ((u F).app (S.X₁⟦(1 : ℤ)⟧))
    (((u F).app S.X₁)⟦(1 : ℤ)⟧') (NatTrans.shift_app_comm (u F) (1 : ℤ) S.X₁)
  change ((u F).app S.X₁)⟦(1 : ℤ)⟧' ≫ ((Q A ⋙ R F).commShiftIso (1 : ℤ)).inv.app S.X₁ =
    ((M F ⋙ Q B).commShiftIso (1 : ℤ)).inv.app S.X₁ ≫ (u F).app (S.X₁⟦(1 : ℤ)⟧) at h
  erw [Functor.commShiftIso_comp_inv_app,Functor.commShiftIso_comp_inv_app,Category.assoc] at h
  exact h

/-- Connecting on genuine derived sections agrees with connecting on
the mapped cochain sequence under the normalized sections units. -/
theorem mappedTriangleConnecting (hS : (S.map (CochainComplex.Plus.ι A)).ShortExact)
    (hT : ((T F S).map (CochainComplex.Plus.ι B)).ShortExact) :
    (u F).app S.X₃ ≫ (R F).map (triangle S hS).mor₃ ≫
        ((R F).commShiftIso (1 : ℤ)).hom.app ((Q A).obj S.X₁) =
      (triangle (T F S) hT).mor₃ ≫ ((u F).app S.X₁)⟦(1 : ℤ)⟧' := by
  let LA := positiveConeSupport S
  let RA := positiveConeInclusion S
  let LB := positiveConeSupport (T F S)
  let RB := positiveConeInclusion (T F S)
  let D := mappedConeIso F S
  let c₀ := ((Q A).commShiftIso (1 : ℤ)).app S.X₁
  let c₁ := ((R F).commShiftIso (1 : ℤ)).app ((Q A).obj S.X₁)
  let c₂ := ((Q B).commShiftIso (1 : ℤ)).app ((M F).obj S.X₁)
  let c₃ := ((M F).commShiftIso (1 : ℤ)).app S.X₁
  let j := c₁.inv ≫ (R F).map c₀.inv ≫ (R F).map ((Q A).map LA)
  have hLA : QuasiIso LA.hom := by
    change QuasiIso (_ ≫ _)
    letI := quasiIso_shiftedLiftShortComplex (S.map (CochainComplex.Plus.ι A)) hS
    infer_instance
  let : IsIso ((Q A).map LA) := Localization.inverts (Q A) (CochainComplex.Plus.quasiIso A) LA hLA
  let : IsIso j := inferInstance
  have hA := triangleConnecting_toPositiveConePlus S hS
  have hB := triangleConnecting_toPositiveConePlus (T F S) hT
  have hL : (M F).map LA = c₃.hom ≫ LB ≫ D.inv := by
    apply (cancel_mono D.hom).mp
    erw [mappedConeSupport, Category.assoc,Category.assoc,D.inv_hom_id,Category.comp_id]
    rfl
  have hR : (M F).map RA = RB ≫ D.inv := by
    apply (cancel_mono D.hom).mp
    erw [mappedConeInclusion, Category.assoc,D.inv_hom_id,Category.comp_id]
  have huL : (u F).app (S.X₁⟦(1 : ℤ)⟧) ≫ (R F).map ((Q A).map LA) =
      (Q B).map ((M F).map LA) ≫ (u F).app (boundedCochainCone S.g) := (u F).naturality LA |>.symm
  have huR : (u F).app S.X₃ ≫ (R F).map ((Q A).map RA) =
      (Q B).map ((M F).map RA) ≫ (u F).app (boundedCochainCone S.g) := (u F).naturality RA |>.symm
  have huS := unitAtShift F S
  have hm := congrArg (R F).map hA
  simp only [Functor.map_comp] at hm
  apply (cancel_mono j).mp
  change ((u F).app S.X₃ ≫ (R F).map (triangle S hS).mor₃ ≫ c₁.hom) ≫ j = _
  simp only [j,Category.assoc,c₁.hom_inv_id_assoc]
  erw [hm,huR]
  erw [reassoc_of% huS,huL,hL,hR]
  simp only [Functor.map_comp,Category.assoc]
  have hc₃ : (Q B).map (((M F).commShiftIso (1 : ℤ)).inv.app S.X₁) ≫ (Q B).map c₃.hom = 𝟙 _ :=
    ((Q B).mapIso c₃).inv_hom_id
  erw [reassoc_of% hc₃, reassoc_of% hB]

#print axioms mappedTriangleConnecting

end
end MumfordUpstream.BoundedBelowShortExactTriangle
