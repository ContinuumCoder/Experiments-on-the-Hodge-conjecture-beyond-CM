import OAI.Algebra.Homology.DerivedCategoryConeNaturality
import OAI.Algebra.Homology.LinearDualNaturality
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! The cochain representative of the connecting map in the actual
restriction cone, with its sign fixed by the relative inclusion. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory
open CochainComplex CochainComplex.mappingCone
open OAI.Algebra.Homology.CoconeShortExactNaturality.CochainComplex.mappingCocone
open OAI.Algebra.Homology.LinearDualNaturality.CategoryTheory.ShortComplex
open OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {R : Type} [CommRing R]

/-- The actual short-complex lift into a restriction cone sends a
relative cochain to its positive inclusion in the ambient summand. -/
theorem shiftedLiftShortComplex_f
    (S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ)) (n : ℤ) :
    (shiftedLiftShortComplex S).f n =
      (S.X₁.shiftFunctorObjXIso 1 n (n + 1) rfl).hom ≫
        S.f.f (n + 1) ≫ (inl S.g).v (n + 1) n (by omega) := by
  simp [shiftedLiftShortComplex, rotateHomotopyEquiv, CochainComplex.mappingCone.map,
    lift_desc_f _ _ _ _ _ _ _ _ _ rfl, HomComplex.Cochain.leftShift, shiftFunctorObjXIso]

/-- For a complement cocycle and an ambient lift, the corresponding
cone cocycle differs from the positive relative differential of that
lift by the boundary of the explicit ambient cone cochain. -/
theorem cone_inr_sub_shiftedLift_eq_boundary
    (S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ)) (n : ℤ)
    (a : S.X₁.X (n + 1)) (b : S.X₂.X n) (c : S.X₃.X n)
    (hLift : S.g.f n b = c) (hDifferential : S.f.f (n + 1) a = S.X₂.d n (n + 1) b)
    (m : ℤ := n - 1) (hm : n + (-1) = m := by omega) :
    (inr S.g).f n c -
        (shiftedLiftShortComplex S).f n
          ((S.X₁.shiftFunctorObjXIso 1 n (n + 1) rfl).inv a) =
      (mappingCone S.g).d m n ((inl S.g).v n m hm b) := by
  have h := ConcreteCategory.congr_hom
    (inl_v_d S.g n m (n + 1) hm (by omega)) b
  rw [shiftedLiftShortComplex_f]
  change (inr S.g).f n c -
      (inl S.g).v (n + 1) n (by omega)
        (S.f.f (n + 1) ((S.X₁.shiftFunctorObjXIso 1 n (n + 1) rfl).hom
          ((S.X₁.shiftFunctorObjXIso 1 n (n + 1) rfl).inv a))) = _
  rw [Iso.inv_hom_id_apply, hDifferential, ← hLift]
  exact h.symm

#print axioms cone_inr_sub_shiftedLift_eq_boundary

private theorem class_eq_of_boundary (T : ShortComplex (ModuleCat.{0} R))
    (x y : LinearMap.ker T.g.hom) (b : T.X₁) (hb : T.moduleCatToCycles b = x - y) :
    moduleCatHomologyClass T x = moduleCatHomologyClass T y := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← hb]
  change T.moduleCatHomologyIso.inv (T.moduleCatToCycles.range.mkQ (T.moduleCatToCycles b)) = 0
  have h : T.moduleCatToCycles.range.mkQ (T.moduleCatToCycles b) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, rfl⟩
  rw [h, map_zero]

/-- The canonical cone comparison sends the relative differential
of any ambient lift to the class of the original complement cocycle.
This is the cohomological form of the explicit positive sign formula. -/
theorem positiveRelativeConeClass_eq_complementInclusion
    (S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ)) (hS : S.ShortExact) (n : ℤ)
    (a : LinearMap.ker ((S.X₁.sc (n + 1)).g.hom)) (b : S.X₂.X n)
    (c : LinearMap.ker ((S.X₃.sc n).g.hom))
    (hLift : S.g.f n b = c.val) (hDifferential : S.f.f (n + 1) a.val = S.X₂.d n (n + 1) b) :
    (shortExactHomologyIsoCone S hS n (n + 1) (by omega)).hom
        (moduleCatHomologyClass (S.X₁.sc (n + 1)) a) =
      HomologicalComplex.homologyMap (inr S.g) n (moduleCatHomologyClass (S.X₃.sc n) c) := by
  let C := ModuleCat.{0} R
  let s := (shiftShortComplexFunctorIso C 1 n (n + 1) (by omega)).inv.app S.X₁
  let ℓ := (HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map (shiftedLiftShortComplex S)
  let j := (HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map (inr S.g)
  let a' := moduleCatCycleMap s a
  have hs : s.τ₂ = (S.X₁.shiftFunctorObjXIso 1 n (n + 1) rfl).inv := by
    simp [s, shiftShortComplexFunctorIso, shiftShortComplexFunctor', shiftEval, shiftFunctorObjXIso]
  have hsa : a'.val = (S.X₁.shiftFunctorObjXIso 1 n (n + 1) rfl).inv a.val := by
    change s.τ₂ a.val = _
    rw [hs]
    rfl
  have hClassShift : ((ShiftSequence.shiftIso C 1 n (n + 1) (by omega)).inv.app S.X₁)
      (moduleCatHomologyClass (S.X₁.sc (n + 1)) a) =
    moduleCatHomologyClass ((S.X₁⟦(1 : ℤ)⟧).sc n) a' := by
    rw [ShiftSequence.shiftIso_inv_app]
    exact moduleCatHomologyClass_naturality s a
  let m := (ComplexShape.up ℤ).prev n
  have hm : n + (-1) = m := by
    symm
    apply (ComplexShape.up ℤ).prev_eq'
    change n + (-1) + 1 = n
    omega
  have hBoundary :
      ((mappingCone S.g).sc n).moduleCatToCycles
          ((inl S.g).v n m hm b) =
        moduleCatCycleMap j c - moduleCatCycleMap ℓ a' := by
    apply Subtype.ext
    change (mappingCone S.g).d m n ((inl S.g).v n m hm b) =
      (inr S.g).f n c.val - (shiftedLiftShortComplex S).f n a'.val
    rw [hsa]
    exact (cone_inr_sub_shiftedLift_eq_boundary S n a.val b c.val hLift hDifferential m hm).symm
  change HomologicalComplex.homologyMap (shiftedLiftShortComplex S) n
      (((ShiftSequence.shiftIso C 1 n (n + 1) (by omega)).inv.app S.X₁)
        (moduleCatHomologyClass (S.X₁.sc (n + 1)) a)) = _
  rw [hClassShift]
  exact (moduleCatHomologyClass_naturality ℓ a').trans
    ((class_eq_of_boundary _ _ _ _ hBoundary).symm.trans
      (moduleCatHomologyClass_naturality j c).symm)

#print axioms positiveRelativeConeClass_eq_complementInclusion

end
end MumfordUpstream.RelativeOpenDeRhamCone
