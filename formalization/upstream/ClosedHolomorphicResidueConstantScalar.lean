import MumfordUpstream.ClosedHolomorphicResidueConstant
import MumfordUpstream.AnalyticCartierStandardScalar
import MumfordUpstream.LocallyConstantCoefficientAugmentation
import MumfordUpstream.IntegerResolutionAugmentation

/-! The normalized ordinary-to-locally-constant comparisons used for the
closed residue intertwine literal complex scalar multiplication. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexCochainScalar
open MumfordUpstream.NativeHolomorphicSheafPullback MumfordUpstream.AbsoluteHolomorphicBettiCoefficients
open MumfordUpstream.PositiveCochainDerivedDirectImage MumfordUpstream.AdditiveClosedSingleReadout
open Mumford.DeligneIntersectionComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.Analysis.DifferentialForms.Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (T : TopCat.{0}) := T.Sheaf B
local instance closedHolomorphicScalarCategory (T : TopCat.{0}) : HasDerivedCategory (A T) :=
  HasDerivedCategory.standard _
private abbrev F (T : TopCat.{0}) (k : ℤ) := DerivedCategory.Plus.singleFunctor (A T) k
private abbrev Q (T : TopCat.{0}) := DerivedCategory.Plus.Q (C := A T)
private abbrev T (D : Over complexBase) := schemeComplexPointsFunctor.obj D
private abbrev LC (X : TopCat.{0}) := (sheafForget X).obj (locallyConstantSheaf X)

@[reassoc]
private theorem singleExtend_hom_comp {C : Type*} [Category C] [Abelian C] {L M : C} (f : L ⟶ M) :
    extendMap ((CochainComplex.single₀ C).map f) (ComplexShape.embeddingUpIntGE 0) ≫
        (extendSingleIso (ComplexShape.embeddingUpIntGE 0) M 0 0 rfl).hom =
      (extendSingleIso (ComplexShape.embeddingUpIntGE 0) L 0 0 rfl).hom ≫
        (CochainComplex.singleFunctor C (0 : ℤ)).map f := by
  have hInv (e : (ComplexShape.up ℕ).Embedding (.up ℤ)) (h : e = ComplexShape.embeddingUpNat)
      (h₀ : e.f 0 = 0) :
      (CochainComplex.singleFunctor C (0 : ℤ)).map f ≫ (extendSingleIso e M 0 0 h₀).inv =
      (extendSingleIso e L 0 0 h₀).inv ≫ extendMap ((CochainComplex.single₀ C).map f) e := by
    subst e
    exact MumfordUpstream.IntegerResolutionAugmentation.extend_single_inv_natural f
  apply (cancel_mono (extendSingleIso (ComplexShape.embeddingUpIntGE 0) M 0 0 rfl).inv).mp
  have hm := hInv (ComplexShape.embeddingUpIntGE 0)
    AbsoluteInjectiveIntegerAugmentation.embeddingUpIntGE_zero_eq_nat rfl
  erw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, hm]
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

private theorem standardLocallyConstant_scalar (X : TopCat.{0}) (s : ℂ) :
    let e := (Q X).map (absoluteStandardAdditiveCoefficients X).hom ≫
      (F X 0).map ((sheafForget X).map (DeRhamResolution.constantComplexLocallyConstantIsoOn X).hom)
    complexStandardConstantDerivedScalar X s ≫ e =
      e ≫ (F X 0).map (locallyConstantComplexScalar X s) := by
  intro e
  let A₀ := DeRhamResolution.constantComplexSheafOn X
  let G := sheafForget X
  let z := CochainComplex.singleFunctor (A X) (0 : ℤ)
  let q := Q X
  let m := complexConstantSheafScalar X s
  let c := (additiveStandardComplexConstantIso X).hom
  let l := (DeRhamResolution.constantComplexLocallyConstantIsoOn X).hom
  let η : singleZero (G.obj A₀) ⟶ singleZero (LC X) := ⟨z.map (G.map l)⟩
  let η' : singleZero (LC X) ⟶ singleZero (LC X) := ⟨z.map (locallyConstantComplexScalar X s)⟩
  let x := (extendSingleIso (ComplexShape.embeddingUpIntGE 0) (complexSupportConstant X) 0 0 rfl).hom
  have hc : m ≫ c ≫ G.map l = (c ≫ G.map l) ≫ locallyConstantComplexScalar X s := by
    rw [← Category.assoc, additiveStandardComplexConstantIso_comp_scalar X s,Category.assoc,
      ← G.map_comp, ← complexSheafScalar_naturality l s,G.map_comp,Category.assoc]
    rfl
  let p := (absoluteStandardAdditiveCoefficients X).hom
  let F₀ := CochainComplex.Plus.fullyFaithfulι (A X)
  -- The coefficient comparison first takes the standard integer single,
  -- then applies the actual sheaf comparison to the locally constant line.
  change q.map (positiveComplexMap (complexStandardConstantScalar X s)) ≫ q.map p ≫
      q.map η = (q.map p ≫ q.map η) ≫ q.map η'
  rw [Category.assoc,← q.map_comp,← q.map_comp,← q.map_comp,← q.map_comp]
  apply congrArg q.map
  apply F₀.map_injective
  have hp : (CochainComplex.Plus.ι (A X)).map p = x ≫ z.map c := F₀.map_preimage _
  simp only [Functor.map_comp,hp,Category.assoc]
  erw [singleExtend_hom_comp_assoc]
  change x ≫ z.map m ≫ z.map c ≫ z.map (G.map l) =
    x ≫ z.map c ≫ z.map (G.map l) ≫ z.map (locallyConstantComplexScalar X s)
  have hc' : z.map m ≫ z.map c ≫ z.map (G.map l) =
      z.map c ≫ z.map (G.map l) ≫ z.map (locallyConstantComplexScalar X s) := by
    rw [← z.map_comp_assoc, ← z.map_comp, Category.assoc, hc]
    simp only [z.map_comp,Category.assoc]
  exact congrArg (x ≫ ·) hc'

/-- The exact ordinary holomorphic comparison preserves the closed
complex coefficient, even after forgetting the module structure. -/
theorem holomorphicOrdinaryToLocallyConstant_scalar (D : Over complexBase)
    [IsIntegral D.left] [Smooth D.hom] (s : ℂ) :
    (Q (T D)).map (positiveComplexMap (analyticOrdinaryHolomorphicScalar D s)) ≫
      (holomorphicOrdinaryToLocallyConstant D).hom =
    (holomorphicOrdinaryToLocallyConstant D).hom ≫ (F (T D) 0).map (locallyConstantComplexScalar (T D) s) := by
  let X := T D
  let q := Q X
  let a := (ordinaryHolomorphicComplexConstantIso D).hom ≫ q.map (constantCochainPlusIso D).inv
  let c := q.map (absoluteStandardAdditiveCoefficients X).hom ≫
    (F X 0).map ((sheafForget X).map (DeRhamResolution.constantComplexLocallyConstantIsoOn X).hom)
  let v := q.map (positiveComplexMap (analyticOrdinaryHolomorphicScalar D s))
  let m := complexStandardConstantDerivedScalar X s
  let t := (F X 0).map (locallyConstantComplexScalar X s)
  have ha : v ≫ a = a ≫ m := ordinaryHolomorphicStandardComparison_scalar D s
  have hc : m ≫ c = c ≫ t := standardLocallyConstant_scalar X s
  have h₀ : (holomorphicOrdinaryToLocallyConstant D).hom = a ≫ c := by
    simp only [holomorphicOrdinaryToLocallyConstant,a,c,q,X,T,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
  change v ≫ (holomorphicOrdinaryToLocallyConstant D).hom =
    (holomorphicOrdinaryToLocallyConstant D).hom ≫ t
  rw [h₀, ← Category.assoc, ha, Category.assoc, hc]
  exact (Category.assoc a c t).symm

#print axioms holomorphicOrdinaryToLocallyConstant_scalar

private abbrev L (D : Over complexBase) [IsIntegral D.left] [Smooth D.hom] :=
  positiveComplex (analyticOrdinaryHolomorphicCochains D)
private abbrev m (D : Over complexBase) [IsIntegral D.left] [Smooth D.hom] (s : ℂ) :=
  positiveComplexMap (analyticOrdinaryHolomorphicScalar D s)

theorem shiftedHolomorphicOrdinaryToLocallyConstant_scalar (D : Over complexBase)
    [IsIntegral D.left] [Smooth D.hom] (s : ℂ) :
    (Q (T D)).map ((m D s)⟦(-1 : ℤ)⟧') ≫ (shiftedHolomorphicOrdinaryToLocallyConstant D).hom =
      (shiftedHolomorphicOrdinaryToLocallyConstant D).hom ≫ (F (T D) 1).map (locallyConstantComplexScalar (T D) s) := by
  let X := T D
  let q := Q X
  let u := (q.commShiftIso (-1 : ℤ)).hom
  let f := (holomorphicOrdinaryToLocallyConstant D).hom
  let sh := shiftFunctor (DerivedCategory.Plus (A X)) (-1 : ℤ)
  let t := locallyConstantComplexScalar X s
  let S := (((DerivedCategory.Plus.singleFunctors (A X)).shiftIso (-1 : ℤ) 1 0 (by decide)).hom)
  have hu : q.map ((m D s)⟦(-1 : ℤ)⟧') ≫ u.app (L D) = u.app (L D) ≫ sh.map (q.map (m D s)) :=
    u.naturality (m D s)
  have hS : sh.map ((F X 0).map t) ≫ S.app (LC X) = S.app (LC X) ≫ (F X 1).map t :=
    S.naturality t
  have hf : q.map (m D s) ≫ f = f ≫ (F X 0).map t := holomorphicOrdinaryToLocallyConstant_scalar D s
  change q.map ((m D s)⟦(-1 : ℤ)⟧') ≫ (u.app (L D) ≫ sh.map f ≫ S.app (LC X)) =
    (u.app (L D) ≫ sh.map f ≫ S.app (LC X)) ≫ (F X 1).map t
  rw [← Category.assoc, hu, Category.assoc, ← sh.map_comp_assoc, hf,
    sh.map_comp_assoc, hS, Category.assoc,Category.assoc]

private abbrev P {X Y : TopCat.{0}} (i : X ⟶ Y) := TopCat.Sheaf.pushforward B i
local instance closedHolomorphicScalarPushAdd {X Y : TopCat.{0}} (i : X ⟶ Y) : (P i).Additive :=
  ⟨by intros; rfl⟩

theorem closedShiftedHolomorphicToLocallyConstant_scalar (D : Over complexBase)
    [IsIntegral D.left] [Smooth D.hom] {W : TopCat.{0}} (i : T D ⟶ W)
    (hi : Topology.IsClosedEmbedding i) (s : ℂ) :
    (Q W).map ((P i).mapCochainComplexPlus.map ((m D s)⟦(-1 : ℤ)⟧')) ≫
        (closedShiftedHolomorphicToLocallyConstant D i hi).hom =
      (closedShiftedHolomorphicToLocallyConstant D i hi).hom ≫
        (F W 1).map ((P i).map (locallyConstantComplexScalar (T D) s)) := by
  let X := T D
  let q := Q W
  let R := (P i).rightDerivedFunctorPlus
  let u := (P i).rightDerivedFunctorPlusUnit
  let e := (additiveClosedSingleTransport i hi 1).hom
  let K := (L D)⟦(-1 : ℤ)⟧
  let z := (m D s)⟦(-1 : ℤ)⟧'
  let t := locallyConstantComplexScalar X s
  let f := (shiftedHolomorphicOrdinaryToLocallyConstant D).hom
  have h₁ : q.map ((P i).mapCochainComplexPlus.map z) ≫ u.app K = u.app K ≫ R.map ((Q X).map z) :=
    u.naturality z
  have h₂ : (Q X).map z ≫ f = f ≫ (F X 1).map t :=
    shiftedHolomorphicOrdinaryToLocallyConstant_scalar D s
  have h₃ : R.map ((F X 1).map t) ≫ e.app (LC X) = e.app (LC X) ≫ (F W 1).map ((P i).map t) :=
    e.naturality t
  change q.map ((P i).mapCochainComplexPlus.map z) ≫ (u.app K ≫ R.map f ≫ e.app (LC X)) =
    (u.app K ≫ R.map f ≫ e.app (LC X)) ≫ (F W 1).map ((P i).map t)
  rw [← Category.assoc, h₁, Category.assoc, ← R.map_comp_assoc, h₂,
    R.map_comp_assoc, h₃, Category.assoc,Category.assoc]

#print axioms closedShiftedHolomorphicToLocallyConstant_scalar

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
