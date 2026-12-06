import MumfordUpstream.AdditivePositiveConeConnecting
import MumfordUpstream.DerivedSESPositiveCone
import MumfordUpstream.BoundedBelowShortExactTriangle

/-! Derived cohomology reads the positive ordinary connecting on the
original integer-indexed additive short exact sequence. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.mappingCone
open MumfordUpstream.DerivedSESPositiveCone
open OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone
open OAI.Algebra.Homology.CoconeShortExactNaturality.CochainComplex.mappingCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev A := AddCommGrpCat.{0}
local instance additiveReadoutDerived : HasDerivedCategory A := HasDerivedCategory.standard _
private abbrev Q := DerivedCategory.Q (C := A)
private abbrev I := DerivedCategory.Plus.ι (C := A)
private abbrev H := DerivedCategory.homologyFunctor A
private abbrev HP := DerivedCategory.Plus.homologyFunctor A
private abbrev QP := DerivedCategory.Plus.Q (C := A)
private abbrev H₀ := HomologicalComplex.homologyFunctor A (.up ℤ)
private abbrev F₀ := DerivedCategory.homologyFunctorFactors A

private theorem fullHomologyShiftReadout (K : CochainComplex A ℤ) (n : ℤ) :
    (H n).map ((Q.commShiftIso (1 : ℤ)).hom.app K) ≫
      ((H 0).shiftIso (1 : ℤ) n (n+1) (by omega)).hom.app (Q.obj K) ≫ (F₀ (n+1)).hom.app K =
    (F₀ n).hom.app (K⟦(1 : ℤ)⟧) ≫ (CochainComplex.ShiftSequence.shiftIso A 1 n (n+1) (by omega)).hom.app K := by
  let f : K⟦(1 : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧ := 𝟙 _
  let b := (F₀ (n+1)).app K
  let g := (Q.commShiftIso (1 : ℤ)).hom.app K
  have hf : ShiftedHom.map f Q = g := by
    change Q.map (𝟙 _) ≫ g = g
    rw [Q.map_id,Category.id_comp]
  have h := DerivedCategory.shiftMap_homologyFunctor_map_Q f n (n+1) (by omega)
  rw [hf] at h
  change (H n).map g ≫ ((H 0).shiftIso (1 : ℤ) n (n+1) (by omega)).hom.app (Q.obj K) =
    (F₀ n).hom.app (K⟦(1 : ℤ)⟧) ≫
      (((H₀ n).map f) ≫ (CochainComplex.ShiftSequence.shiftIso A 1 n (n+1) (by omega)).hom.app K) ≫ b.inv at h
  have h' := congrArg (· ≫ b.hom) h
  simp only [f,(H₀ n).map_id,Category.assoc,b.inv_hom_id,Category.comp_id,Category.id_comp] at h'
  exact h'

/-- The connecting morphism of the full derived triangle computes the
ordinary coboundary with its actual sign. -/
theorem additiveDerivedSESConnecting_readout (S : ShortComplex (CochainComplex A ℤ))
    (hS : S.ShortExact) (n : ℤ) :
    (H 0).shiftMap (n := (1 : ℤ)) (DerivedCategory.triangleOfSESδ hS) n (n+1) (by omega) ≫
      (F₀ (n+1)).hom.app S.X₁ =
    (F₀ n).hom.app S.X₃ ≫ hS.δ n (n+1) rfl := by
  let K := S.X₁
  let C := mappingCone S.g
  let h := H n
  let s := ((H 0).shiftIso (1 : ℤ) n (n+1) (by omega)).app (Q.obj K)
  let t := (CochainComplex.ShiftSequence.shiftIso A 1 n (n+1) (by omega)).app K
  let e := (F₀ (n+1)).app K
  let f := (F₀ n).app (K⟦(1 : ℤ)⟧)
  let g := (F₀ n).app C
  let p := (Q.commShiftIso (1 : ℤ)).app K
  let m := shortExactHomologyIsoCone S hS n (n+1) (by omega)
  let l := shiftedLiftShortComplex S
  let r := inr S.g
  have hx : s.hom ≫ e.hom ≫ m.hom = h.map p.inv ≫ h.map (Q.map l) ≫ g.hom := by
    have ha : h.map p.hom ≫ s.hom ≫ e.hom = f.hom ≫ t.hom := fullHomologyShiftReadout K n
    have hb : m.hom = t.inv ≫ homologyMap l n := rfl
    have hc : h.map (Q.map l) ≫ g.hom = f.hom ≫ homologyMap l n := (F₀ n).hom.naturality l
    apply (cancel_epi (h.map p.hom)).mp
    erw [reassoc_of% ha,hb,Category.assoc,t.hom_inv_id_assoc,← h.map_comp_assoc,
      p.hom_inv_id,h.map_id,Category.id_comp,hc]
  have hy : h.map (DerivedCategory.triangleOfSESδ hS) ≫ h.map p.inv ≫ h.map (Q.map l) =
      h.map (Q.map r) := by
    simp only [← h.map_comp]
    exact congrArg h.map (derivedSESConnecting_toPositiveCone S hS)
  have hz : h.map (Q.map r) ≫ g.hom = (F₀ n).hom.app S.X₃ ≫ homologyMap r n :=
    (F₀ n).hom.naturality r
  apply (cancel_mono m.hom).mp
  change (h.map (DerivedCategory.triangleOfSESδ hS) ≫ s.hom ≫ e.hom) ≫ m.hom = _
  simp only [Category.assoc]
  erw [hx,reassoc_of% hy,hz,additiveConnecting_eq_positiveCone S hS n]

#print axioms additiveDerivedSESConnecting_readout

private theorem additivePlusShiftMap (n : ℤ) {X Y : DerivedCategory.Plus A} (f : X ⟶ Y⟦(1 : ℤ)⟧) :
    (HP 0).shiftMap (n := (1 : ℤ)) f n (n+1) (by omega) =
      (H 0).shiftMap (ShiftedHom.map f I) n (n+1) (by omega) := by
  change (I ⋙ H 0).shiftMap (n := (1 : ℤ)) f n (n+1) (by omega) = _
  simp [Functor.shiftMap,ShiftedHom.map,Functor.shiftIso,Functor.ShiftSequence.leftComp,Functor.map_comp]
  erw [Category.id_comp]
  rfl

/-- Normalized cohomology of a bounded-below cochain model. -/
def additivePlusCochainReadout (K : CochainComplex.Plus A) (n : ℤ) :
    (HP n).obj (QP.obj K) ≅ K.obj.homology n :=
  (H n).mapIso ((DerivedCategory.Plus.QCompιIso A).app K) ≪≫ (F₀ n).app K.obj

open MumfordUpstream.BoundedBelowShortExactTriangle in
/-- The bounded-below model has the same positive connecting readout
as the full derived model of the original cochain sequence. -/
theorem additivePlusSESConnecting_readout (S : ShortComplex (CochainComplex.Plus A))
    (hS : (S.map (CochainComplex.Plus.ι A)).ShortExact) (n : ℤ) :
    (HP 0).shiftMap (n := (1 : ℤ)) (triangle S hS).mor₃ n (n+1) (by omega) ≫
      (additivePlusCochainReadout S.X₁ (n+1)).hom =
    (additivePlusCochainReadout S.X₃ n).hom ≫ hS.δ n (n+1) rfl := by
  let T := triangle S hS
  let e := triangleComparisonIso S hS
  let a := (DerivedCategory.Plus.QCompιIso A).hom.app S.X₁
  let b := (DerivedCategory.Plus.QCompιIso A).hom.app S.X₃
  let f := ShiftedHom.map T.mor₃ I
  let g := DerivedCategory.triangleOfSESδ hS
  let F := H 0
  have he : f ≫ a⟦(1 : ℤ)⟧' = b ≫ g := e.hom.comm₃
  have h : F.shiftMap f n (n+1) (by omega) ≫ (H (n+1)).map a =
      (H n).map b ≫ F.shiftMap g n (n+1) (by omega) := by
    erw [← F.shiftMap_comp, ← F.shiftMap_comp', he]
  change (HP 0).shiftMap (n := (1 : ℤ)) T.mor₃ n (n+1) (by omega) ≫
    (H (n+1)).map a ≫ (F₀ (n+1)).hom.app S.X₁.obj =
    ((H n).map b ≫ (F₀ n).hom.app S.X₃.obj) ≫ hS.δ n (n+1) rfl
  erw [additivePlusShiftMap,reassoc_of% h,additiveDerivedSESConnecting_readout]
  exact (Category.assoc _ _ _).symm

#print axioms additivePlusSESConnecting_readout

end
end MumfordUpstream.RelativeOpenDeRhamCone
