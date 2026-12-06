import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import MumfordUpstream.DerivedSESPositiveCone

/-! The distinguished triangle of a short exact sequence of bounded
below cochain complexes, with its prescribed connecting morphism. -/

namespace MumfordUpstream.BoundedBelowShortExactTriangle

open CategoryTheory CategoryTheory.Pretriangulated

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  (S : ShortComplex (CochainComplex.Plus C))

private abbrev Q := DerivedCategory.Plus.Q (C := C)
private abbrev I := DerivedCategory.Plus.ι (C := C)
private abbrev E := DerivedCategory.Plus.QCompιIso C
private abbrev U := CochainComplex.Plus.ι C

variable (hS : (S.map U).ShortExact)

private def connecting : Q.obj S.X₃ ⟶ (Q.obj S.X₁)⟦(1 : ℤ)⟧ :=
  (DerivedCategory.TStructure.t.plus.fullyFaithfulι (C := DerivedCategory C)).preimage
    (E.hom.app S.X₃ ≫ DerivedCategory.triangleOfSESδ hS ≫
      (E.inv.app S.X₁)⟦(1 : ℤ)⟧' ≫ (I.commShiftIso (1 : ℤ)).inv.app (Q.obj S.X₁))

def triangle : Triangle (DerivedCategory.Plus C) :=
  Triangle.mk (Q.map S.f) (Q.map S.g) (connecting S hS)

def triangleComparisonIso :
    I.mapTriangle.obj (triangle S hS) ≅ DerivedCategory.triangleOfSES hS := by
  refine Triangle.isoMk (I.mapTriangle.obj (triangle S hS)) (DerivedCategory.triangleOfSES hS)
    (E.app S.X₁) (E.app S.X₂) (E.app S.X₃) ?_ ?_ ?_
  · exact E.hom.naturality S.f
  · exact E.hom.naturality S.g
  · change (I.map (connecting S hS) ≫ (I.commShiftIso (1 : ℤ)).hom.app (Q.obj S.X₁)) ≫
        (E.hom.app S.X₁)⟦(1 : ℤ)⟧' =
      E.hom.app S.X₃ ≫ DerivedCategory.triangleOfSESδ hS
    rw [connecting, Functor.FullyFaithful.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    have hShift : (E.inv.app S.X₁)⟦(1 : ℤ)⟧' ≫ (E.hom.app S.X₁)⟦(1 : ℤ)⟧' = 𝟙 _ :=
      (shiftFunctor (DerivedCategory C) (1 : ℤ)).mapIso (E.app S.X₁) |>.inv_hom_id
    have hFinal : (E.inv.app S.X₁)⟦(1 : ℤ)⟧' ≫
        𝟙 ((I ⋙ shiftFunctor (DerivedCategory C) (1 : ℤ)).obj (Q.obj S.X₁)) ≫
        (E.hom.app S.X₁)⟦(1 : ℤ)⟧' = 𝟙 _ :=
      (congrArg (fun r => (E.inv.app S.X₁)⟦(1 : ℤ)⟧' ≫ r) (Category.id_comp _)).trans hShift
    exact (congrArg (fun r => E.hom.app S.X₃ ≫ DerivedCategory.triangleOfSESδ hS ≫ r) hFinal).trans
      (congrArg (E.hom.app S.X₃ ≫ ·) (Category.comp_id _))

theorem triangle_distinguished :
    triangle S hS ∈ distTriang (DerivedCategory.Plus C) := by
  apply (I.map_distinguished_iff _).mp
  exact isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished hS) _
    (triangleComparisonIso S hS)

theorem triangleConnecting_naturality (m : S ⟶ S) :
    (triangle S hS).mor₃ ≫ (Q.map m.τ₁)⟦(1 : ℤ)⟧' =
      Q.map m.τ₃ ≫ (triangle S hS).mor₃ := by
  let d := (triangle S hS).mor₃
  let u := (I.commShiftIso (1 : ℤ)).hom.app (Q.obj S.X₁)
  let a := (E.hom.app S.X₁)⟦(1 : ℤ)⟧'
  let b := E.hom.app S.X₃
  let m' := U.mapShortComplex.map m
  let D := DerivedCategory.Q (C := C)
  let δ := DerivedCategory.triangleOfSESδ hS
  have hd : (I.map d ≫ u) ≫ a = b ≫ δ := (triangleComparisonIso S hS).hom.comm₃
  have hu : I.map ((Q.map m.τ₁)⟦(1 : ℤ)⟧') ≫ u = u ≫ (I.map (Q.map m.τ₁))⟦(1 : ℤ)⟧' :=
    (I.commShiftIso (1 : ℤ)).hom.naturality (Q.map m.τ₁)
  have ha : (I.map (Q.map m.τ₁))⟦(1 : ℤ)⟧' ≫ a = a ≫ (D.map m'.τ₁)⟦(1 : ℤ)⟧' := by
    let F := shiftFunctor (DerivedCategory C) (1 : ℤ)
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (E.hom.naturality m.τ₁)).trans (F.map_comp _ _))
  have hb : I.map (Q.map m.τ₃) ≫ b = b ≫ D.map m'.τ₃ := E.hom.naturality m.τ₃
  have hδ : δ ≫ (D.map m'.τ₁)⟦(1 : ℤ)⟧' = D.map m'.τ₃ ≫ δ :=
    DerivedCategory.triangleOfSESδ_naturality hS hS m'
  apply I.map_injective
  rw [I.map_comp,I.map_comp]
  apply (cancel_mono (u ≫ a)).mp
  simp only [Category.assoc,reassoc_of% hu,ha]
  rw [← Category.assoc u,← Category.assoc (I.map d),← Category.assoc (I.map d),hd,
    Category.assoc,hδ,← Category.assoc b,← hb,Category.assoc]

#print axioms triangleConnecting_naturality

open MumfordUpstream.DerivedSESPositiveCone
open OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone

/-- In the full derived category, the connecting arrow of the bounded
below triangle is the positive inclusion of the complement into its cone. -/
theorem triangleConnecting_toPositiveCone :
    I.map (triangle S hS).mor₃ ≫ (I.commShiftIso (1 : ℤ)).hom.app (Q.obj S.X₁) ≫
      ((E.hom.app S.X₁)⟦(1 : ℤ)⟧') ≫
      ((DerivedCategory.Q (C := C)).commShiftIso (1 : ℤ)).inv.app S.X₁.obj ≫
      (DerivedCategory.Q (C := C)).map (shiftedLiftShortComplex (S.map U)) =
    E.hom.app S.X₃ ≫ (DerivedCategory.Q (C := C)).map (CochainComplex.mappingCone.inr S.g.hom) := by
  let E₀ := triangleComparisonIso S hS
  have hE : (I.map (triangle S hS).mor₃ ≫ (I.commShiftIso (1 : ℤ)).hom.app (Q.obj S.X₁)) ≫
      ((E.hom.app S.X₁)⟦(1 : ℤ)⟧') = E.hom.app S.X₃ ≫ DerivedCategory.triangleOfSESδ hS :=
    E₀.hom.comm₃
  rw [← Category.assoc,← Category.assoc,← Category.assoc,hE,Category.assoc,Category.assoc]
  exact congrArg (E.hom.app S.X₃ ≫ ·) (derivedSESConnecting_toPositiveCone (S.map U) hS)

#print axioms triangle_distinguished
#print axioms triangleConnecting_toPositiveCone

end
end MumfordUpstream.BoundedBelowShortExactTriangle
