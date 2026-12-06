import MumfordUpstream.InvertibleProjectionMate
import OAI.AlgebraicGeometry.SheafCohomology.Projective.InvertibleTensorEquivalence

/-! The projection mate has the usual tensor-adjunction formula,
with the literal monoidal comparison and the counit. -/

namespace MumfordUpstream

open CategoryTheory MonoidalCategory BraidedCategory
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open EquivalenceRightAdjointMate

noncomputable section

universe u₁ u₂ v₁ v₂
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (L : C ⥤ D) [L.Monoidal] {M P : C} (e : M ⊗ P ≅ 𝟙_ C)

private abbrev tensorCounit (e : M ⊗ P ≅ 𝟙_ C) (X : C) : M ⊗ (P ⊗ X) ⟶ X :=
  (α_ M P X).inv ≫ (e.hom ▷ X) ≫ (λ_ X).hom

private abbrev imageEval : L.obj M ⊗ L.obj P ≅ 𝟙_ D :=
  Functor.Monoidal.μIso L M P ≪≫ L.mapIso e ≪≫ (Functor.Monoidal.εIso L).symm

@[reassoc] private theorem mapTensorCounit (X : C) :
    (Functor.Monoidal.μIso L M (P ⊗ X)).hom ≫ L.map (tensorCounit e X) =
      (L.obj M ◁ (Functor.Monoidal.μIso L P X).inv) ≫ tensorCounit (imageEval L e) (L.obj X) := by
  apply (cancel_epi (L.obj M ◁ (Functor.Monoidal.μIso L P X).hom)).mp
  let F := L
  change (F.obj M ◁ Functor.LaxMonoidal.μ F P X) ≫ Functor.LaxMonoidal.μ F M (P ⊗ X) ≫
    F.map ((α_ M P X).inv ≫ (e.hom ▷ X) ≫ (λ_ X).hom) =
      (F.obj M ◁ Functor.LaxMonoidal.μ F P X) ≫
        (F.obj M ◁ (Functor.Monoidal.μIso F P X).inv) ≫ tensorCounit (imageEval F e) (F.obj X)
  have hμ : (F.obj M ◁ Functor.LaxMonoidal.μ F P X) ≫
      (F.obj M ◁ (Functor.Monoidal.μIso F P X).inv) = 𝟙 _ := by
    rw [← whiskerLeft_comp]
    exact (congrArg (F.obj M ◁ ·) (Functor.Monoidal.μIso F P X).hom_inv_id).trans (whiskerLeft_id _ _)
  rw [Functor.map_comp,Functor.map_comp,reassoc_of% hμ]
  rw [Functor.LaxMonoidal.associativity_inv_assoc]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc]
  change _ = (α_ (F.obj M) (F.obj P) (F.obj X)).inv ≫
    (((Functor.LaxMonoidal.μ F M P) ≫ F.map e.hom ≫ (Functor.Monoidal.εIso F).inv) ▷ F.obj X) ≫
    (λ_ (F.obj X)).hom
  rw [Functor.LaxMonoidal.left_unitality F X]
  simp only [comp_whiskerRight,Category.assoc]
  have hε : (Functor.Monoidal.εIso F).inv ▷ F.obj X ≫ Functor.LaxMonoidal.ε F ▷ F.obj X = 𝟙 _ := by
    rw [← comp_whiskerRight]
    exact (congrArg (· ▷ F.obj X) (Functor.Monoidal.εIso F).inv_hom_id).trans (id_whiskerRight _ _)
  rw [reassoc_of% hε]

private abbrev EC := InvertibleTensorEquivalence.tensorLeftEquivalenceOfInverse M P e (β_ P M ≪≫ e)
private abbrev ED := InvertibleTensorEquivalence.tensorLeftEquivalenceOfInverse (L.obj M) (L.obj P)
  (imageEval L e) (β_ (L.obj P) (L.obj M) ≪≫ imageEval L e)

theorem invertibleTensorProjection_hom (U : D ⥤ C) (adj : L ⊣ U) (d : D) :
    let r := inverseEquivalenceCommutesWithRightAdjoint (EC e) (ED L e) L U adj
      (Functor.Monoidal.commTensorLeft M (F := L)).symm
    r.hom.app d = adj.homEquiv (P ⊗ U.obj d) (L.obj P ⊗ d)
      ((Functor.Monoidal.μIso L P (U.obj d)).inv ≫ (L.obj P ◁ adj.counit.app d)) := by
  let A := L.obj M
  let B := L.obj P
  let U₀ := U.obj d
  let X := L.obj U₀
  let ed := ED L e
  let r := inverseEquivalenceCommutesWithRightAdjoint (EC e) ed L U adj
    (Functor.Monoidal.commTensorLeft M (F := L)).symm
  let t : P ⊗ U₀ ⟶ U.obj (B ⊗ d) := r.hom.app d
  let c : X ⟶ d := adj.counit.app d
  let v : L.obj (P ⊗ U₀) ⟶ B ⊗ X := (Functor.Monoidal.μIso L P U₀).inv
  have h := inverseEquivalenceCommutesWithRightAdjoint_counit (EC e) ed L U adj
    (Functor.Monoidal.commTensorLeft M (F := L)).symm d
  change (A ◁ L.map t) ≫ (A ◁ adj.counit.app (B ⊗ d)) ≫ tensorCounit (imageEval L e) d =
    (Functor.Monoidal.μIso L M (P ⊗ U₀)).hom ≫ L.map (tensorCounit e U₀) ≫ c at h
  rw [mapTensorCounit_assoc] at h
  have hc := ed.counit.naturality c
  change (A ◁ (B ◁ c)) ≫ tensorCounit (imageEval L e) d = tensorCounit (imageEval L e) X ≫ c at hc
  have h' : (A ◁ L.map t) ≫ (A ◁ adj.counit.app (B ⊗ d)) ≫ tensorCounit (imageEval L e) d =
      (A ◁ v) ≫ (tensorCounit (imageEval L e) X ≫ c) := by
    simpa only [tensorCounit,Category.assoc] using h
  rw [← hc,← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc] at h'
  let : (tensorLeft A).IsEquivalence := ed.isEquivalence_functor
  let : IsIso (tensorCounit (imageEval L e) d) := inferInstanceAs (IsIso (ed.counit.app d))
  have ht : L.map t ≫ adj.counit.app (B ⊗ d) = v ≫ (B ◁ c) :=
    (tensorLeft A).map_injective ((cancel_mono (tensorCounit (imageEval L e) d)).mp h')
  change t = adj.homEquiv (P ⊗ U₀) (B ⊗ d) (v ≫ (B ◁ c))
  apply (adj.homEquiv (P ⊗ U₀) (B ⊗ d)).symm.injective
  exact (adj.homEquiv_counit (P ⊗ U₀) (B ⊗ d) t).trans
    (ht.trans ((adj.homEquiv (P ⊗ U₀) (B ⊗ d)).symm_apply_apply _).symm)

#print axioms mapTensorCounit
#print axioms invertibleTensorProjection_hom

end
end MumfordUpstream
