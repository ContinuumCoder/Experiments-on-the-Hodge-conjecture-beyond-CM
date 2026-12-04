import MumfordUpstream.CurveSurfaceDerivedBettiClasses
import MumfordUpstream.DerivedPlusShiftHomology
import Mumford.CurveLerayShift

/-! # The source shift in the native Betti comparison is the Leray shift -/

namespace MumfordUpstream.CurveSurfaceLerayShiftNormalization

open CategoryTheory Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveLerayShift
open MumfordUpstream.CurveSurfaceDerivedGlobal MumfordUpstream.CurveSurfaceDerivedBettiClasses
open MumfordUpstream.DerivedPlusShiftHomology
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev E := ComplexShape.embeddingUpNat
private abbrev k := (-4 : ℤ)
private abbrev I := CochainComplex.Plus.ι R
private abbrev Hc := HomologicalComplex.homologyFunctor R (.up ℤ)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) R).isRightAdjoint
local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).CommShift ℤ := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

private abbrev K {C S : TopCat.{0}} (f : C ⟶ S) :=
  Basic.singularCochains Q (TopCat.of ((Opens.map f).obj (⊤ : Opens S)))
private abbrev Qm := DerivedCategory.Plus.Q (C := R)
private abbrev H := DerivedCategory.Plus.homologyFunctor R
private abbrev L {C S : TopCat.{0}} (f : C ⟶ S) : CochainComplex.Plus R :=
  ⟨(K f).extend E, ⟨0, inferInstance⟩⟩
private abbrev F (S : TopCat.{0}) := derivedRationalGlobalSections S
private abbrev τ (n : ℤ) (M : CochainComplex.Plus R) :=
  (DerivedCategory.homologyFunctorFactors R n).app M.obj

variable {C S : TopCat.{0}} (f : C ⟶ S)
  [LocallyPathConnectedSpace C] [StronglyLocallyContractibleSpace C] [MetrizableSpace C]
  (J : InjectiveResolution (constantRationalSheaf C))

/-- The ordinary Betti group in degree one, obtained from the same unshifted
native comparison as the degree-five operation. -/
def nativeDegreeOneBettiIso : (K f).homology 1 ≅ (rationalHypercohomology S 1).obj (directImageConstant f) :=
  ((K f).extendHomologyIso E (rfl : E.f 1 = (1 : ℤ))).symm ≪≫ (τ 1 (L f)).symm ≪≫
    (H 1).mapIso (nativeBettiGlobalIso f J)

/-- In the Leray calculation the source of the surface action is shifted
back by four through exactly the same canonical comparison. -/
theorem surfaceSourceBettiIso_eq_native_leray_shift :
    (surfaceSourceBettiIso f J).hom ≫
      (hypercohomologyShiftIso S k 5 1 (by decide)).hom.app (directImageConstant f) =
    (nativeDegreeOneBettiIso f J).hom := by
  let M := L f
  let β := nativeBettiGlobalIso f J
  let ε := ((K f).extendHomologyIso E (rfl : E.f 1 = (1 : ℤ))).inv
  let σ := ((Hc 0).shiftIso k 5 1 (by decide)).app M.obj
  let w := (Qm.commShiftIso k).app M
  let s := (I.commShiftIso k).app M
  let ζ := ((F S).commShiftIso k).app (directImageConstant f)
  let T := shiftFunctor (DerivedCategory.Plus R) k
  let a := ((H 0).shiftIso k 5 1 (by decide)).app (Qm.obj M)
  let b := ((H 0).shiftIso k 5 1 (by decide)).app ((F S).obj (directImageConstant f))
  have hNat : (H 5).map (T.map β.hom) ≫ b.hom = a.hom ≫ (H 1).map β.hom :=
    ((H 0).shiftIso k 5 1 (by decide)).hom.naturality β.hom
  have hC : (H 5).map w.hom ≫ a.hom ≫ (τ 1 M).hom =
      (τ 5 (M⟦k⟧)).hom ≫ (Hc 5).map s.hom ≫ σ.hom :=
    shift_homology_normalized R M k 5 1 (by decide)
  have hC' : σ.inv ≫ (Hc 5).map s.inv ≫ (τ 5 (M⟦k⟧)).inv ≫ (H 5).map w.hom ≫ a.hom = (τ 1 M).inv := by
    apply (cancel_mono (τ 1 M).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id]
    rw [hC, (τ 5 (M⟦k⟧)).inv_hom_id_assoc]
    let S := (Hc 5).mapIso s
    change σ.inv ≫ S.inv ≫ S.hom ≫ σ.hom = _
    rw [S.inv_hom_id_assoc, σ.inv_hom_id]
  change (ε ≫ σ.inv ≫ (Hc 5).map s.inv ≫ (τ 5 (M⟦k⟧)).inv ≫ (H 5).map w.hom ≫
    (H 5).map (T.map β.hom) ≫ (H 5).map ζ.inv) ≫ ((H 5).map ζ.hom ≫ b.hom) =
    ε ≫ (τ 1 M).inv ≫ (H 1).map β.hom
  let z := (H 5).mapIso ζ
  change (ε ≫ σ.inv ≫ (Hc 5).map s.inv ≫ (τ 5 (M⟦k⟧)).inv ≫ (H 5).map w.hom ≫
    (H 5).map (T.map β.hom) ≫ z.inv) ≫ (z.hom ≫ b.hom) = _
  simp only [Category.assoc, z.inv_hom_id_assoc]
  rw [hNat, reassoc_of% hC']

#print axioms surfaceSourceBettiIso_eq_native_leray_shift

end

end MumfordUpstream.CurveSurfaceLerayShiftNormalization
