import MumfordUpstream.DerivedExactCohomologyShift

/-! Scalar restriction for global cohomology respects the same shift as
the natural comparison of the globally derived original functors. -/

namespace MumfordUpstream.DerivedGlobalScalarShift

open CategoryTheory CategoryTheory.Limits
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.DerivedExactCohomologyShift

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

variable {C D E V : Type*} [Category C] [Category D] [Category E] [Category V]
  [Abelian C] [Abelian D] [Abelian E] [Abelian V]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [HasDerivedCategory V]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
  (F : C ⥤ D) (J : C ⥤ E) (G : D ⥤ V) (U : E ⥤ V)
  [F.Additive] [J.Additive] [G.Additive] [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

private abbrev Fd := F.rightDerivedFunctorPlus
private abbrev Jd := J.rightDerivedFunctorPlus
private abbrev Gd := G.rightDerivedFunctorPlus
private abbrev Ud := U.rightDerivedFunctorPlus
private abbrev H (W : Type*) [Category W] [Abelian W] [HasDerivedCategory W] (n : ℤ) :=
  DerivedCategory.Plus.homologyFunctor W n
private abbrev s (W : Type*) [Category W] [Abelian W] [HasDerivedCategory W] (n m : ℤ) (h : -2+n=m) :=
  ((H W 0).shiftIso (-2 : ℤ) n m h).hom
private abbrev b (n : ℤ) := (derivedExactCohomologyNatIso U n).hom

variable (η : Fd F ⋙ Gd G ≅ Jd J ⋙ Ud U)

/-- Global cohomology recovers the original scalars through the specified
natural comparison between the derived functors. -/
def scalarGlobalCohomologyIso (n : ℤ) (K : DerivedCategory.Plus C) :
    (H V n).obj ((Gd G).obj ((Fd F).obj K)) ≅ U.obj ((H E n).obj ((Jd J).obj K)) :=
  (H V n).mapIso (η.app K) ≪≫ (derivedExactCohomologyNatIso U n).app ((Jd J).obj K)

theorem scalarGlobalCohomologyIso_naturality (n : ℤ) {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    (H V n).map ((Gd G).map ((Fd F).map f)) ≫ (scalarGlobalCohomologyIso F J G U η n L).hom =
      (scalarGlobalCohomologyIso F J G U η n K).hom ≫ U.map ((H E n).map ((Jd J).map f)) := by
  have hη := η.hom.naturality f
  have hU := (b U n).naturality ((Jd J).map f)
  change (H V n).map ((Gd G).map ((Fd F).map f)) ≫ (H V n).map (η.hom.app L) ≫ (b U n).app ((Jd J).obj L) =
    ((H V n).map (η.hom.app K) ≫ (b U n).app ((Jd J).obj K)) ≫ U.map ((H E n).map ((Jd J).map f))
  change (Gd G).map ((Fd F).map f) ≫ η.hom.app L = η.hom.app K ≫ (Ud U).map ((Jd J).map f) at hη
  change (H V n).map ((Ud U).map ((Jd J).map f)) ≫ (b U n).app ((Jd J).obj L) =
    (b U n).app ((Jd J).obj K) ≫ U.map ((H E n).map ((Jd J).map f)) at hU
  rw [← (H V n).map_comp_assoc,hη,(H V n).map_comp_assoc,hU,Category.assoc]

/-- Remove the normal degree shift before or after the canonical change
of scalars on global cohomology. -/
theorem scalarGlobalCohomologyIso_shiftTwo [NatTrans.CommShift η.hom ℤ] (n m : ℤ) (h : -2+n=m)
    (K : DerivedCategory.Plus C) :
    (H V n).map ((Gd G).map (((Fd F).commShiftIso (-2 : ℤ)).hom.app K)) ≫
      (H V n).map (((Gd G).commShiftIso (-2 : ℤ)).hom.app ((Fd F).obj K)) ≫
      (s V n m h).app ((Gd G).obj ((Fd F).obj K)) ≫ (scalarGlobalCohomologyIso F J G U η m K).hom =
    (scalarGlobalCohomologyIso F J G U η n (K⟦(-2 : ℤ)⟧)).hom ≫
      U.map ((H E n).map (((Jd J).commShiftIso (-2 : ℤ)).hom.app K) ≫ (s E n m h).app ((Jd J).obj K)) := by
  let a := (Gd G).map (((Fd F).commShiftIso (-2 : ℤ)).hom.app K)
  let c := ((Gd G).commShiftIso (-2 : ℤ)).hom.app ((Fd F).obj K)
  let g := ((Jd J).commShiftIso (-2 : ℤ)).hom.app K
  let t := ((Ud U).commShiftIso (-2 : ℤ)).hom.app ((Jd J).obj K)
  let T := shiftFunctor (DerivedCategory.Plus V) (-2 : ℤ)
  let A := (Gd G).obj ((Fd F).obj K)
  let B := (Ud U).obj ((Jd J).obj K)
  let e : A ⟶ B := η.hom.app K
  let e' := η.hom.app (K⟦(-2 : ℤ)⟧)
  have hη : a ≫ c ≫ T.map e = e' ≫ (Ud U).map g ≫ t := by
    simpa only [a,c,g,t,e,e',T,Functor.commShiftIso_comp_hom_app,Category.assoc] using
      NatTrans.shift_app_comm η.hom (-2 : ℤ) K
  have hs : (H V n).map (T.map e) ≫ (s V n m h).app B = (s V n m h).app A ≫ (H V m).map e :=
    (s V n m h).naturality e
  have hU := derivedExactCohomologyNatIso_shiftTwo U ((Jd J).obj K) n m h
  have hN : (H V n).map ((Ud U).map g) ≫ (b U n).app (((Jd J).obj K)⟦(-2 : ℤ)⟧) =
      (b U n).app ((Jd J).obj (K⟦(-2 : ℤ)⟧)) ≫ U.map ((H E n).map g) := (b U n).naturality g
  change (H V n).map a ≫ (H V n).map c ≫ (s V n m h).app A ≫ (H V m).map e ≫ (b U m).app ((Jd J).obj K) =
    ((H V n).map e' ≫ (b U n).app ((Jd J).obj (K⟦(-2 : ℤ)⟧))) ≫
      U.map ((H E n).map g ≫ (s E n m h).app ((Jd J).obj K))
  have hη' : (a ≫ c) ≫ T.map e = e' ≫ (Ud U).map g ≫ t :=
    (Category.assoc _ _ _).trans hη
  rw [← reassoc_of% hs,← (H V n).map_comp_assoc,← (H V n).map_comp_assoc,hη']
  simp only [(H V n).map_comp,Category.assoc]
  rw [hU,reassoc_of% hN,U.map_comp]

#print axioms scalarGlobalCohomologyIso_shiftTwo

end
end MumfordUpstream.DerivedGlobalScalarShift
