import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-! The exact change of coefficients on a cochain complex respects the
ordinary homology identification for an even degree shift. -/

namespace MumfordUpstream.CochainExactShiftHomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private abbrev M := F.mapHomologicalComplex (.up ℤ)
private abbrev S (B : Type*) [Category B] [Abelian B] (n : ℤ) := shortComplexFunctor B (.up ℤ) n
private abbrev σ (B : Type*) [Category B] [Abelian B] (n m : ℤ) (h : -2 + n = m) :=
  CochainComplex.shiftShortComplexFunctorIso B (-2 : ℤ) n m h

private theorem shiftShortComplex_map (K : CochainComplex C ℤ) (n m : ℤ) (h : -2 + n = m) :
    (S D n).map (((M F).commShiftIso (-2 : ℤ)).hom.app K) ≫ (σ D n m h).hom.app ((M F).obj K) =
      (F.mapShortComplex).map ((σ C n m h).hom.app K) := by
  ext <;>
    simp [σ,CochainComplex.shiftShortComplexFunctorIso,CochainComplex.shiftShortComplexFunctor',
      Functor.mapHomologicalComplex_commShiftIso_hom_app_f,XIsoOfEq,eqToHom_map]

/-- The cochain model identifies a shift by two before or after changing coefficients. -/
theorem cochainExactShiftHomology_hom (K : CochainComplex C ℤ) (n m : ℤ) (h : -2 + n = m) :
    homologyMap (((M F).commShiftIso (-2 : ℤ)).hom.app K) n ≫
      (CochainComplex.ShiftSequence.shiftIso D (-2 : ℤ) n m h).hom.app ((M F).obj K) ≫
      ((K.sc m).mapHomologyIso F).hom =
    (((K⟦(-2 : ℤ)⟧).sc n).mapHomologyIso F).hom ≫
      F.map ((CochainComplex.ShiftSequence.shiftIso C (-2 : ℤ) n m h).hom.app K) := by
  rw [CochainComplex.ShiftSequence.shiftIso_hom_app, CochainComplex.ShiftSequence.shiftIso_hom_app]
  change ShortComplex.homologyMap ((S D n).map (((M F).commShiftIso (-2 : ℤ)).hom.app K)) ≫ _ = _
  rw [← Category.assoc, ← ShortComplex.homologyMap_comp, shiftShortComplex_map F K n m h]
  exact ShortComplex.mapHomologyIso_hom_naturality ((σ C n m h).hom.app K) F

#print axioms cochainExactShiftHomology_hom

end
end MumfordUpstream.CochainExactShiftHomology
