import Mumford.CurveDerivedGlobalGerm
import Mumford.DeligneIntersectionBoundary

/-!
# Recovering the edge kernel from a germ

For a derived object concentrated weakly above the indicated degree, its
first cohomology presheaf in an injective model is already a sheaf. Thus
injectivity of ordinary section evaluation on that sheaf gives injectivity
on the first possible derived global-to-stalk map.
-/

namespace Mumford.CurveDerivedLocalEdge

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor TopologicalSpace Opposite
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedGlobalGerm Mumford.CurveDerivedPushforward

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

private abbrev sheafHomology {S : TopCat.{0}} (D : DerivedCategory.Plus (RationalSheaves S)) (n : ℤ) :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) n).obj D

/-- Point evaluation on actual global sections of a rational sheaf. -/
def evalGerm {S : TopCat.{0}} (s : S) (F : RationalSheaves S) : F.1.obj (op ⊤) ⟶
    (TopCat.Presheaf.stalkFunctor Coeff s).obj F.1 :=
  TopCat.Presheaf.germ F.1 ⊤ s (by trivial)

/-- In the first possible degree, injectivity of a section's ordinary
germ at the point implies injectivity of its derived hypercohomology germ. -/
theorem upperDegreeGerm_injective {S : TopCat.{0}} (s : S) (D : DerivedCategory.Plus (RationalSheaves S))
    (n : ℤ) [D.IsGE n] (h : Function.Injective (evalGerm s (sheafHomology D n)).hom) :
    Function.Injective ((DerivedCategory.Plus.homologyFunctor Coeff n).map ((derivedGlobalGerm s).app D)).hom := by
  obtain ⟨I, hI, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso D n
  let K := (InjectiveObject.ι (RationalSheaves S)).mapCochainComplexPlus.obj I
  have hK : K.obj.IsStrictlyGE n := by
    change CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι (RationalSheaves S)).mapHomologicalComplex (.up ℤ)).obj I.obj) n
    rwa [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
  let F := TopCat.Sheaf.forget Coeff S
  let K' := (F.mapHomologicalComplex (.up ℤ)).obj K.obj
  let C := K.obj.sc n
  have hzero : C.f = 0 := by
    change K.obj.d ((ComplexShape.up ℤ).prev n) n = 0
    rw [CochainComplex.prev]
    exact (CochainComplex.isZero_of_isStrictlyGE K.obj n (n - 1) (by omega)).eq_of_src _ _
  have hF : F.PreservesLeftHomologyOf C := F.preservesLeftHomology_of_zero_f C hzero
  let A : K'.homology n ≅ F.obj (K.obj.homology n) := C.mapHomologyIso F
  let B : K.obj.homology n ≅ sheafHomology D n :=
    ((DerivedCategory.homologyFunctorFactors (RationalSheaves S) n).app K.obj).symm ≪≫
        (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) n).mapIso e
  let E := A ≪≫ F.mapIso B
  let gg := TopCat.Presheaf.germ (K'.homology n) ⊤ s (by trivial)
  have he : Function.Injective gg.hom := by
    intro x y heq
    apply (ConcreteCategory.bijective_of_isIso (E.hom.app (op ⊤))).1
    apply h
    have w : gg ≫ (TopCat.Presheaf.stalkFunctor Coeff s).map E.hom = E.hom.app (op ⊤) ≫
      evalGerm s (sheafHomology D n) := TopCat.Presheaf.stalkFunctor_map_germ ⊤ s (by trivial) E.hom
    exact (ConcreteCategory.congr_hom w x).symm.trans
      ((congrArg ((TopCat.Presheaf.stalkFunctor Coeff s).map E.hom).hom heq).trans (ConcreteCategory.congr_hom w y))
  let G := injectiveGermDiagram s I D e n
  have hG : Function.Injective (G.sections.hom ≫ gg).hom :=
    he.comp (ConcreteCategory.bijective_of_isIso G.sections.hom).1
  intro x y heq
  apply hG
  have hcomm : (DerivedCategory.Plus.homologyFunctor Coeff n).map ((derivedGlobalGerm s).app D) ≫ G.stalk.hom =
    G.sections.hom ≫ gg := G.commute
  exact (ConcreteCategory.congr_hom hcomm x).symm.trans
    ((congrArg G.stalk.hom.hom heq).trans (ConcreteCategory.congr_hom hcomm y))

/-- In the first possible degree, the family of derived germs jointly
detects a cohomology class, by the sheaf property in that degree. -/
theorem upperDegreeGerms_eq_zero {S : TopCat.{0}} (s₀ : S)
    (D : DerivedCategory.Plus (RationalSheaves S)) (n : ℤ) [D.IsGE n]
    (x : (rationalHypercohomology S n).obj D)
    (hx : ∀ s : S, (DerivedCategory.Plus.homologyFunctor Coeff n).map
      ((derivedGlobalGerm s).app D) x = 0) : x = 0 := by
  obtain ⟨I, hI, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso D n
  let K := (InjectiveObject.ι (RationalSheaves S)).mapCochainComplexPlus.obj I
  have hK : K.obj.IsStrictlyGE n := by
    change CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι (RationalSheaves S)).mapHomologicalComplex (.up ℤ)).obj I.obj) n
    rwa [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
  let F := TopCat.Sheaf.forget Coeff S
  let K' := (F.mapHomologicalComplex (.up ℤ)).obj K.obj
  let C := K.obj.sc n
  have hZero : C.f = 0 := by
    change K.obj.d ((ComplexShape.up ℤ).prev n) n = 0
    rw [CochainComplex.prev]
    exact (CochainComplex.isZero_of_isStrictlyGE K.obj n (n - 1) (by omega)).eq_of_src _ _
  have hF : F.PreservesLeftHomologyOf C := F.preservesLeftHomology_of_zero_f C hZero
  let A : K'.homology n ≅ F.obj (K.obj.homology n) := C.mapHomologyIso F
  let B : K.obj.homology n ≅ sheafHomology D n :=
    ((DerivedCategory.homologyFunctorFactors (RationalSheaves S) n).app K.obj).symm ≪≫
        (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) n).mapIso e
  let E := A ≪≫ F.mapIso B
  let G (s : S) := injectiveGermDiagram s I D e n
  let y := E.hom.app (op ⊤) ((G s₀).sections.hom x)
  have hG : ∀ s : S, evalGerm s (sheafHomology D n) y = 0 := by
    intro s
    let g := TopCat.Presheaf.germ (K'.homology n) ⊤ s (by trivial)
    have hg : g ((G s₀).sections.hom x) = 0 := by
      change g ((G s).sections.hom x) = _
      have H := ConcreteCategory.congr_hom (G s).commute x
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx s, map_zero] at H
      exact H.symm
    have hE := ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ ⊤ s (by trivial) E.hom)
      ((G s₀).sections.hom x)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hg, map_zero] at hE
    exact hE.symm
  let Γ := (rationalGlobalSections_topIso S).app (sheafHomology D n)
  have hz : Γ.inv y = 0 := by
    apply rationalGlobalSections_eq_zero_of_germs_eq_zero
    intro s
    change evalGerm s (sheafHomology D n) (Γ.hom (Γ.inv y)) = _
    rw [show Γ.hom (Γ.inv y) = y from ConcreteCategory.congr_hom Γ.inv_hom_id y]
    exact hG s
  have hy : y = 0 := (ConcreteCategory.bijective_of_isIso Γ.inv).1 (hz.trans (map_zero _).symm)
  apply (ConcreteCategory.bijective_of_isIso (G s₀).sections.hom).1
  apply (ConcreteCategory.bijective_of_isIso (E.hom.app (op ⊤))).1
  rw [map_zero,map_zero]
  exact hy

#print axioms upperDegreeGerm_injective
#print axioms upperDegreeGerms_eq_zero

end

end Mumford.CurveDerivedLocalEdge
