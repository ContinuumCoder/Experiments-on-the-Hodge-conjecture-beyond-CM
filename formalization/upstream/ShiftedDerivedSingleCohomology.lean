import Mumford.TwoTermHypercohomology
import OAI.Algebra.Homology.MapExtend
import Mathlib.CategoryTheory.Abelian.RightDerived

/-! # Derived cohomology of a sheaf placed in a single degree -/

namespace MumfordUpstream.ShiftedDerivedSingleCohomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]

private def shiftedResolution (A : C) (k : ℤ) : CochainComplex.Plus C :=
  ⟨(injectiveResolution A).cocomplex.extend (ComplexShape.embeddingUpIntGE k), ⟨k, inferInstance⟩⟩

private def shiftedResolutionMap (A : C) (k : ℤ) :
    Mumford.TwoTermHypercohomology.single A k ⟶ shiftedResolution A k :=
  ⟨(extendSingleIso (ComplexShape.embeddingUpIntGE k) A 0 k (by simp)).inv ≫
    extendMap (injectiveResolution A).ι (ComplexShape.embeddingUpIntGE k)⟩

private theorem shiftedResolutionMap_quasiIso (A : C) (k : ℤ) : QuasiIso (shiftedResolutionMap A k).hom := by
  let : QuasiIso (injectiveResolution A).ι := (injectiveResolution A).quasiIso
  let : QuasiIso (extendMap (injectiveResolution A).ι (ComplexShape.embeddingUpIntGE k)) :=
    (quasiIso_extendMap_iff _ _).mpr inferInstance
  change QuasiIso (_ ≫ extendMap (injectiveResolution A).ι (ComplexShape.embeddingUpIntGE k))
  infer_instance

/-- Resolving a single-degree complex is computed by the ordinary injective
resolution, shifted to start in the indicated degree. -/
def shiftedSingleDerivedCohomologyIso (A : C) (k : ℤ) (q : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (k + (q : ℤ))).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C k).obj A)) ≅
        (F.rightDerived q).obj A := by
  let E := ComplexShape.embeddingUpIntGE k
  let I := shiftedResolution A k
  let R := injectiveResolution A
  let Q := DerivedCategory.Plus.Q (C := C)
  let H := DerivedCategory.Plus.homologyFunctor D (k + (q : ℤ))
  let J := (F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let a := shiftedResolutionMap A k
  have ha : IsIso (Q.map a) := Localization.inverts Q (CochainComplex.Plus.quasiIso C) a
    (shiftedResolutionMap_quasiIso A k)
  have hI : IsIso (F.rightDerivedFunctorPlusUnit.app I) := by
    letI : ∀ n, Injective (R.cocomplex.X n) := R.injective
    letI : ∀ n, Injective (I.obj.X n) := fun _ => by
      change Injective ((R.cocomplex.extend E).X _)
      infer_instance
    simp only [F.rightDerivedFunctorPlusUnit_app]
    infer_instance
  let e := F.rightDerivedFunctorPlus.mapIso (@asIso _ _ _ _ (Q.map a) ha)
  let u := @asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app I) hI
  let s := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso F R.cocomplex E
  let e₀ : E.f q = k + (q : ℤ) := rfl
  exact H.mapIso (e ≪≫ u.symm) ≪≫
    (DerivedCategory.homologyFunctorFactors D (k + (q : ℤ))).app (F.mapCochainComplexPlus.obj I).obj ≪≫
    (HomologicalComplex.homologyFunctor D (.up ℤ) (k + (q : ℤ))).mapIso s ≪≫
    J.extendHomologyIso E e₀ ≪≫ (R.isoRightDerivedObj F q).symm

#print axioms shiftedSingleDerivedCohomologyIso

end

end MumfordUpstream.ShiftedDerivedSingleCohomology
