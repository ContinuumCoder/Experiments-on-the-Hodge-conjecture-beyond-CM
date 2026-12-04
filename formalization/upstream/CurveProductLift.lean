import MumfordUpstream.AuxiliaryCurveProductPullback
import MumfordUpstream.GaussianCompactGraphProjective

/-! The ordinary universal property of the right-associated compact curve product. -/

namespace Mumford.Betti

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open OAI.AlgebraicGeometry
open Mumford.GeometricCorrespondences
open MumfordUpstream.GaussianAuxiliaryCurves

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase

theorem curveProduct_hom_ext {X : CS} {n : ℕ} (C : Fin (n + 1) → Variety)
    (f g : X ⟶ (productOfCurves C).toOver)
    (h : ∀ i, f ≫ curveFactorProjection C i = g ≫ curveFactorProjection C i) : f = g := by
  induction n with
  | zero =>
    have he := h 0
    change f ≫ 𝟙 _ = g ≫ 𝟙 _ at he
    simpa only [Category.comp_id] using he
  | succ n ih =>
    let C' : Fin (n + 1) → Variety := fun i => C i.succ
    let Y := productOfCurves C'
    let π₁ := nativeProductFst (C 0) Y
    let π₂ := nativeProductSnd (C 0) Y
    have h₁ : f ≫ π₁ = g ≫ π₁ := h 0
    have h₂ : f ≫ π₂ = g ≫ π₂ := by
      apply ih C'
      intro j
      rw [Category.assoc,Category.assoc]
      exact h j.succ
    exact CartesianMonoidalCategory.hom_ext _ _ h₁ h₂

@[reassoc] theorem curveProductMap_projection {n : ℕ} (C D : Fin (n + 1) → Variety)
    (f : ∀ i, (C i).toOver ⟶ (D i).toOver) (i : Fin (n + 1)) :
    curveProductMap C D f ≫ curveFactorProjection D i = curveFactorProjection C i ≫ f i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.eq_zero i
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ n ih =>
    let C' : Fin (n + 1) → Variety := fun j => C j.succ
    let D' : Fin (n + 1) → Variety := fun j => D j.succ
    let f' (j : Fin (n + 1)) : (C' j).toOver ⟶ (D' j).toOver := f j.succ
    let g := curveProductMap C' D' f'
    let a := nativeProductFst (C 0) (productOfCurves C') ≫ f 0
    let b := nativeProductSnd (C 0) (productOfCurves C') ≫ g
    refine Fin.cases ?_ (fun j => ?_) i
    · exact lift_fst a b
    · change lift a b ≫ (nativeProductSnd (D 0) (productOfCurves D') ≫ curveFactorProjection D' j) =
        (nativeProductSnd (C 0) (productOfCurves C') ≫ curveFactorProjection C' j) ≫ f' j
      rw [← Category.assoc, show lift a b ≫ nativeProductSnd (D 0) (productOfCurves D') = b from lift_snd a b]
      rw [show b = nativeProductSnd (C 0) (productOfCurves C') ≫ g from rfl, Category.assoc, ih C' D' f' j,
        Category.assoc]

/-- The categorical product of the component schemes with the same
right association used in the projective presentation. -/
def curveOrderedProductScheme : {n : ℕ} → (Fin (n + 1) → Variety) → CS
  | 0, C => (C 0).toOver
  | n + 1, C => (C 0).toOver ⨯ curveOrderedProductScheme (n := n) (fun i => C i.succ)

def curveOrderedProductProjection : {n : ℕ} → (C : Fin (n + 1) → Variety) →
    ∀ i, curveOrderedProductScheme C ⟶ (C i).toOver
  | 0, C => Fin.cases (𝟙 (C 0).toOver) (fun i => i.elim0)
  | _ + 1, C => Fin.cases prod.fst
      (fun i => prod.snd ≫ curveOrderedProductProjection (fun j => C j.succ) i)

def curveOrderedProductLift {X : CS} : {n : ℕ} → (C : Fin (n + 1) → Variety) →
    (∀ i, X ⟶ (C i).toOver) → (X ⟶ curveOrderedProductScheme C)
  | 0, _, f => f 0
  | _ + 1, C, f => prod.lift (f 0)
      (curveOrderedProductLift (fun i => C i.succ) (fun i => f i.succ))

@[reassoc] theorem curveOrderedProductLift_projection {X : CS} {n : ℕ}
    (C : Fin (n + 1) → Variety) (f : ∀ i, X ⟶ (C i).toOver) (i : Fin (n + 1)) :
    curveOrderedProductLift C f ≫ curveOrderedProductProjection C i = f i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.eq_zero i
    exact Category.comp_id _
  | succ n ih =>
    let C' : Fin (n + 1) → Variety := fun i => C i.succ
    let f' : ∀ i, X ⟶ (C' i).toOver := fun i => f i.succ
    let a := curveOrderedProductLift C' f'
    refine Fin.cases ?_ (fun j => ?_) i
    · exact prod.lift_fst (f 0) a
    · change prod.lift (f 0) a ≫ prod.snd ≫ curveOrderedProductProjection C' j = f' j
      rw [prod.lift_snd_assoc]
      exact ih C' f' j

theorem curveOrderedProduct_hom_ext {X : CS} {n : ℕ} (C : Fin (n + 1) → Variety)
    (f g : X ⟶ curveOrderedProductScheme C)
    (h : ∀ i, f ≫ curveOrderedProductProjection C i = g ≫ curveOrderedProductProjection C i) : f = g := by
  induction n with
  | zero =>
    have h₀ := h 0
    change f ≫ 𝟙 _ = g ≫ 𝟙 _ at h₀
    simpa only [Category.comp_id] using h₀
  | succ n ih =>
    apply prod.hom_ext
    · exact h 0
    · apply ih (fun j => C j.succ)
      intro j
      rw [Category.assoc, Category.assoc]
      exact h j.succ

def curveOrderedProductMap : {n : ℕ} → (C D : Fin (n + 1) → Variety) →
    (∀ i, (C i).toOver ⟶ (D i).toOver) → (curveOrderedProductScheme C ⟶ curveOrderedProductScheme D)
  | 0, _, _, f => f 0
  | n + 1, C, D, f => prod.map (f 0)
    (curveOrderedProductMap (n := n) (fun i => C i.succ) (fun i => D i.succ) (fun i => f i.succ))

@[reassoc] theorem curveOrderedProductMap_projection {n : ℕ} (C D : Fin (n + 1) → Variety)
    (f : ∀ i, (C i).toOver ⟶ (D i).toOver) (i : Fin (n + 1)) :
    curveOrderedProductMap C D f ≫ curveOrderedProductProjection D i =
      curveOrderedProductProjection C i ≫ f i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.eq_zero i
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact prod.map_fst _ _
    · let C' : Fin (n + 1) → Variety := fun k => C k.succ
      let D' : Fin (n + 1) → Variety := fun k => D k.succ
      let f' (k : Fin (n + 1)) : (C' k).toOver ⟶ (D' k).toOver := f k.succ
      change prod.map (f 0) (curveOrderedProductMap C' D' f') ≫
        (prod.snd ≫ curveOrderedProductProjection D' j) =
        (prod.snd ≫ curveOrderedProductProjection C' j) ≫ f' j
      rw [prod.map_snd_assoc, ih C' D' f' j, Category.assoc]

/-- The comparison preserves each of the actual geometric projections. -/
def curveOrderedProductPresentation : {n : ℕ} → (C : Fin (n + 1) → Variety) →
    (productOfCurves C).toOver ≅ curveOrderedProductScheme C
  | 0, _ => Iso.refl _
  | n + 1, C => (productTensorIso (C 0).toOver (productOfCurves (fun i => C i.succ)).toOver).symm ≪≫
      prod.mapIso (Iso.refl _) (curveOrderedProductPresentation (n := n) (fun i => C i.succ))

private theorem productTensorIso_inv_first (X Y : Variety) :
    (productTensorIso X.toOver Y.toOver).inv ≫ prod.fst = nativeProductFst X Y := by
  apply Over.OverMorphism.ext
  exact Over.prodLeftIsoPullback_inv_fst X.toOver Y.toOver

@[reassoc] private theorem productTensorIso_inv_second (X Y : Variety) :
    (productTensorIso X.toOver Y.toOver).inv ≫ prod.snd = nativeProductSnd X Y := by
  apply Over.OverMorphism.ext
  exact Over.prodLeftIsoPullback_inv_snd X.toOver Y.toOver

@[reassoc] theorem curveOrderedProductPresentation_projection {n : ℕ}
    (C : Fin (n + 1) → Variety) (i : Fin (n + 1)) :
    (curveOrderedProductPresentation C).hom ≫ curveOrderedProductProjection C i =
      curveFactorProjection C i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.eq_zero i
    exact Category.id_comp _
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((productTensorIso _ _).inv ≫ prod.map (𝟙 _) _) ≫ prod.fst = _
      rw [Category.assoc,prod.map_fst,Category.comp_id]
      exact productTensorIso_inv_first (C 0) (productOfCurves fun i => C i.succ)
    · let T : Fin (n + 1) → Variety := fun i => C i.succ
      let Y := productOfCurves T
      let e := productTensorIso (C 0).toOver Y.toOver
      let k := (curveOrderedProductPresentation T).hom
      change (e.inv ≫ prod.map (𝟙 _) k) ≫ (prod.snd ≫ curveOrderedProductProjection T j) =
        nativeProductSnd (C 0) Y ≫ curveFactorProjection T j
      rw [Category.assoc,prod.map_snd_assoc,ih T j]
      exact productTensorIso_inv_second_assoc (C 0) Y _

/-- The compact product comparison intertwines the maps on the actual
component curves. -/
theorem curveOrderedProductPresentation_naturality {n : ℕ} (C D : Fin (n + 1) → Variety)
    (f : ∀ i, (C i).toOver ⟶ (D i).toOver) :
    (curveOrderedProductPresentation C).hom ≫ curveOrderedProductMap C D f =
      curveProductMap C D f ≫ (curveOrderedProductPresentation D).hom := by
  apply curveOrderedProduct_hom_ext D
  intro i
  rw [Category.assoc, curveOrderedProductMap_projection, curveOrderedProductPresentation_projection_assoc,
    Category.assoc, curveOrderedProductPresentation_projection, curveProductMap_projection]

#print axioms curveProductLift_projection
#print axioms curveProduct_hom_ext
#print axioms curveOrderedProductPresentation_projection
#print axioms curveOrderedProductPresentation_naturality

end
end Mumford.Betti
