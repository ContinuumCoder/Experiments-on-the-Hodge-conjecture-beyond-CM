import MumfordUpstream.CurveSurfaceDerivedGlobal
import MumfordUpstream.CurveSurfaceActionCocycles
import MumfordUpstream.SurfaceShiftedCocycleClass

/-! # The native family operation on ordinary degree-one and degree-five classes -/

namespace MumfordUpstream.CurveSurfaceDerivedBettiClasses

open CategoryTheory Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.CurveSurfaceDerivedGlobal MumfordUpstream.CurveSurfaceGlobalCochainSquare
open MumfordUpstream.CurveSurfaceOpenCochainSquare MumfordUpstream.CurveSurfaceActionCocycles
open MumfordUpstream.CurveFamilyCochainAction MumfordUpstream.CurveFamilyDerivedAction
open MumfordUpstream.SurfaceCochainShift MumfordUpstream.SurfaceShiftedCocycleClass MumfordUpstream.FiniteCoverCochainTrace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev e := ComplexShape.embeddingUpNat
private abbrev k := (-4 : ℤ)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) R).isRightAdjoint
local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).CommShift ℤ := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

private abbrev i := CochainComplex.Plus.ι R
private abbrev ΓD (S : TopCat.{0}) := derivedRationalGlobalSections S
private abbrev QM := DerivedCategory.Plus.Q (C := R)
private abbrev T := shiftFunctor (DerivedCategory.Plus R) k
private abbrev H := DerivedCategory.Plus.homologyFunctor R 5
private abbrev τ (L : CochainComplex.Plus R) := (DerivedCategory.homologyFunctorFactors R 5).app L.obj

private abbrev OU {A S : TopCat.{0}} (x : A ⟶ S) := (Opens.map x).obj (⊤ : Opens S)
private abbrev KC {A S : TopCat.{0}} (x : A ⟶ S) := K (TopCat.of (OU x))
private abbrev KP {A S : TopCat.{0}} (x : A ⟶ S) : CochainComplex.Plus R :=
  ⟨(KC x).extend e, ⟨0, inferInstance⟩⟩

variable {A S : TopCat.{0}} (x : A ⟶ S) [LocallyPathConnectedSpace A]
  [StronglyLocallyContractibleSpace A] [MetrizableSpace A]
  (I : InjectiveResolution (constantRationalSheaf A))

/-- The actual degree-one Betti group of the curve in the shifted native
global-sections complex, using the specified preimage cochain model. -/
def surfaceSourceBettiIso : (KC x).homology 1 ≅
    (rationalHypercohomology S 5).obj ((directImageConstant x)⟦k⟧) := by
  let L := KP x
  let σ := ((HomologicalComplex.homologyFunctor R (.up ℤ) 0).shiftIso k 5 1 (by decide)).app L.obj
  exact ((KC x).extendHomologyIso e (rfl : e.f 1 = (1 : ℤ))).symm ≪≫ σ.symm ≪≫
    (homologyFunctor R (.up ℤ) 5).mapIso ((i.commShiftIso k).app L).symm ≪≫ (τ (L⟦k⟧)).symm ≪≫
    H.mapIso ((QM.commShiftIso k).app L) ≪≫ H.mapIso (T.mapIso (nativeBettiGlobalIso x I)) ≪≫
    H.mapIso (((ΓD S).commShiftIso k).app (directImageConstant x)).symm

/-- The target ordinary degree-five Betti group with the same native
global comparison. -/
def surfaceTargetBettiIso : (rationalHypercohomology S 5).obj (directImageConstant x) ≅ (KC x).homology 5 :=
  H.mapIso (nativeBettiGlobalIso x I).symm ≪≫ τ (KP x) ≪≫ (KC x).extendHomologyIso e (rfl : e.f 5 = (5 : ℤ))

variable {E X C : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (f : X ⟶ S) (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace C] [StronglyLocallyContractibleSpace C] [MetrizableSpace C]
  (IX : InjectiveResolution (constantRationalSheaf X)) (IC : InjectiveResolution (constantRationalSheaf C))

/-- The specified native sheaf map acts on ordinary classes through the
actual cochain cup and trace, with the original sign and scale. -/
theorem nativeSurfaceAction_on_cocycle (γ : cochainCocycles (K E) 4)
    (a : cochainCocycles (KC g) 1) :
    ((surfaceSourceBettiIso g IC).hom ≫ (rationalHypercohomology S 5).map
        (actionDerived P f q g h γ.val ((mem_cochainCocycles_iff _ _ _).mp γ.property) IC IX) ≫
        (surfaceTargetBettiIso f IX).hom) (cochainClass (KC g) 1 a) =
    cochainClass (KC f) 5 (surfaceActionCocycle P f q g h ⊤ γ 1 a) := by
  let η := ((mem_cochainCocycles_iff (K E) 4 γ.val).mp γ.property)
  let α := actionDerived P f q g h γ.val η IC IX
  let G := ΓD S
  let N := surfaceGlobalPlus P f q g h γ.val η
  let n := openActionShifted P f q g h γ.val η ⊤
  let β := nativeBettiGlobalIso g IC
  let β' := nativeBettiGlobalIso f IX
  let s := ((i.commShiftIso k).app (KP g))
  let w := (QM.commShiftIso k).app (KP g)
  let ζ := (G.commShiftIso k).app (directImageConstant g)
  let v := ((HomologicalComplex.homologyFunctor R (.up ℤ) 0).shiftIso k 5 1 (by decide)).app (KP g).obj
  let e₀ := ((KC g).extendHomologyIso e (rfl : e.f 1 = (1 : ℤ))).inv
  let e₁ := ((KC f).extendHomologyIso e (rfl : e.f 5 = (5 : ℤ))).hom
  let a₀ := cochainClass (KC g) 1 a
  let b := surfaceActionCocycle P f q g h ⊤ γ 1 a
  have t := nativeSurfaceAction_global_square f IX P q g h γ.val η IC
  have ht : (T.map β.hom ≫ ζ.inv ≫ G.map α) = w.inv ≫ QM.map N ≫ β'.hom := t
  have hcoh : H.map w.hom ≫ H.map (T.map β.hom) ≫ H.map ζ.inv ≫ H.map (G.map α) ≫
      H.map β'.inv = H.map (QM.map N) := by
    have t' := congrArg (fun z => w.hom ≫ z ≫ β'.inv) ht
    simp only [Category.assoc, w.hom_inv_id_assoc, β'.hom_inv_id, Category.comp_id] at t'
    simpa only [Functor.map_comp, Category.assoc] using congrArg H.map t'
  have hNat : H.map (QM.map N) ≫ (τ (KP f)).hom =
      (τ ((KP g)⟦k⟧)).hom ≫ homologyMap N.hom 5 :=
    (DerivedCategory.homologyFunctorFactors R 5).hom.naturality N.hom
  have hs : homologyMap s.inv 5 ≫ homologyMap N.hom 5 = homologyMap n 5 := by
    have eN : N.hom = s.hom ≫ n := rfl
    rw [eN, ← homologyMap_comp, s.inv_hom_id_assoc]
  change (e₀ ≫ v.inv ≫ homologyMap s.inv 5 ≫ (τ ((KP g)⟦k⟧)).inv ≫ H.map w.hom ≫
    H.map (T.map β.hom) ≫ H.map ζ.inv ≫ H.map (G.map α) ≫ H.map β'.inv ≫ (τ (KP f)).hom ≫ e₁) a₀ = _
  rw [reassoc_of% hcoh, reassoc_of% hNat, Iso.inv_hom_id_assoc, reassoc_of% hs]
  exact shiftedMap_cochainClass (actionDegree P f q g h γ.val ⊤) (actionDegree_d P f q g h γ.val η ⊤) 1 a b
    (surfaceActionCocycle_val P f q g h ⊤ γ 1 a).symm

#print axioms nativeSurfaceAction_on_cocycle

end

end MumfordUpstream.CurveSurfaceDerivedBettiClasses
