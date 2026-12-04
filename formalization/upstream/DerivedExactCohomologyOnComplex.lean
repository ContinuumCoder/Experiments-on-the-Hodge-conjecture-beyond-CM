import MumfordUpstream.DerivedExactTruncation

/-! # Cohomology of the exact derived image of a specified cochain complex -/

namespace MumfordUpstream.DerivedExactCohomologyOnComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private abbrev R := F.rightDerivedFunctorPlus
private abbrev Q := DerivedCategory.Plus.Q (C := C)
private abbrev Q' := DerivedCategory.Plus.Q (C := D)
private abbrev K' (K : CochainComplex.Plus C) := F.mapCochainComplexPlus.obj K
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor D n

private def exactUnitIso (K : CochainComplex.Plus C) :
    (Q' (D := D)).obj (K' F K) ≅ (R F).obj (Q.obj K) :=
  @asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app K) (isIso_rightDerivedUnit_of_exact F K)

/-- The comparison uses the given geometric cochain complex and the
universal exact-functor unit. -/
def derivedExactCohomologyOnComplexIso (K : CochainComplex.Plus C) (n : ℤ) :
    (H (D := D) n).obj ((R F).obj (Q.obj K)) ≅ F.obj (K.obj.homology n) :=
  (H n).mapIso (exactUnitIso F K).symm ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app (K' F K).obj ≪≫
    (K.obj.sc n).mapHomologyIso F

/-- The cohomology comparison for the specified cochain models preserves
the map induced by an actual map of complexes. -/
theorem derivedExactCohomologyOnComplexIso_naturality
    {K L : CochainComplex.Plus C} (a : K ⟶ L) (n : ℤ) :
    (H n).map ((R F).map (Q.map a)) ≫ (derivedExactCohomologyOnComplexIso F L n).hom =
      (derivedExactCohomologyOnComplexIso F K n).hom ≫ F.map (homologyMap a.hom n) := by
  let P := R F
  let A := K' F K
  let B := K' F L
  let b := F.mapCochainComplexPlus.map a
  let v := exactUnitIso F K
  let w := exactUnitIso F L
  let e := DerivedCategory.homologyFunctorFactors D n
  let h := H (D := D) n
  let s := (K.obj.sc n).mapHomologyIso F
  let t := (L.obj.sc n).mapHomologyIso F
  have h₁ : P.map (Q.map a) ≫ w.inv = v.inv ≫ (Q' (D := D)).map b := by
    have hu : (Q' (D := D)).map b ≫ w.hom = v.hom ≫ P.map (Q.map a) :=
      F.rightDerivedFunctorPlusUnit.naturality a
    exact (Iso.comp_inv_eq w).mpr (((Iso.eq_inv_comp v).mpr hu.symm).trans
      (Category.assoc _ _ _).symm)
  have h₂ : h.map ((Q' (D := D)).map b) ≫ e.hom.app B.obj = e.hom.app A.obj ≫ homologyMap b.hom n :=
    e.hom.naturality b.hom
  have h₃ : homologyMap b.hom n ≫ t.hom = s.hom ≫ F.map (homologyMap a.hom n) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor C (.up ℤ) n).map a.hom) F
  change h.map (P.map (Q.map a)) ≫ (h.map w.inv ≫ (e.hom.app B.obj ≫ t.hom)) =
    (h.map v.inv ≫ (e.hom.app A.obj ≫ s.hom)) ≫ F.map (homologyMap a.hom n)
  calc
    _ = h.map (P.map (Q.map a) ≫ w.inv) ≫ e.hom.app B.obj ≫ t.hom := by
      rw [h.map_comp]; simp only [Category.assoc]
    _ = h.map v.inv ≫ (h.map ((Q' (D := D)).map b) ≫ e.hom.app B.obj) ≫ t.hom := by
      rw [h₁, h.map_comp]; simp only [Category.assoc]
    _ = h.map v.inv ≫ e.hom.app A.obj ≫ (homologyMap b.hom n ≫ t.hom) := by
      rw [h₂]; simp only [Category.assoc]
    _ = _ := by rw [h₃]; simp only [Category.assoc]

#print axioms derivedExactCohomologyOnComplexIso_naturality

end

end MumfordUpstream.DerivedExactCohomologyOnComplex
