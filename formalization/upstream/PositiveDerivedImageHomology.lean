import MumfordUpstream.PositiveDerivedImageNaturality
import MumfordUpstream.DerivedPushforwardCoefficient

/-! Nonvanishing on an injective cochain model detects the actual
homology map of the derived direct image comparison. -/

namespace MumfordUpstream.PositiveCochainDerivedDirectImage

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MumfordUpstream.DerivedExactCohomologyFunctor
open Mumford.DeligneIntersectionComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (P : A ⥤ B) [P.Additive]

private abbrev Q := DerivedCategory.Plus.Q (C := B)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor B n
private abbrev N := ComplexShape.embeddingUpIntGE 0

private def homologyOfQ (n : ℤ) :
    (Q (B := B)) ⋙ H (B := B) n ≅
      CochainComplex.Plus.ι B ⋙ homologyFunctor B (.up ℤ) n :=
  Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso B) (DerivedCategory.homologyFunctor B n) ≪≫
    Functor.isoWhiskerLeft (CochainComplex.Plus.ι B) (DerivedCategory.homologyFunctorFactors B n)

/-- If the cochain map from a nonnegative complex to the ordinary
direct image of an injective complex is nonzero on homology, the same
holds for the associated right-derived comparison. -/
theorem positiveDerivedImage_homology_nonzero
    {K : CochainComplex B ℕ} {I : CochainComplex A ℕ}
    (hI : ∀ n, Injective ((positiveComplex I).obj.X n))
    (u : K ⟶ (P.mapHomologicalComplex (.up ℕ)).obj I) (n : ℕ)
    (hu : homologyMap u n ≠ 0) :
    (H (B := B) (n : ℤ)).map (positiveCochainToRightDerivedPushforward P K I u) ≠ 0 := by
  let I₀ := positiveComplex I
  let e := mapExtendCanonicalIso P I N
  let f : positiveComplex K ⟶ P.mapCochainComplexPlus.obj I₀ := ⟨extendMap u N ≫ e.inv⟩
  let h := H (B := B) (n : ℤ)
  let q := Q (B := B)
  let η := P.rightDerivedFunctorPlusUnit.app I₀
  let : ∀ n, Injective (I₀.obj.X n) := hI
  let : IsIso η := isIso_rightDerivedUnit_of_injective P I₀
  let : IsIso (h.map η) := h.map_isIso η
  intro hz
  change h.map (q.map f ≫ η) = 0 at hz
  rw [h.map_comp] at hz
  have hzero : h.map (q.map f) = 0 := (cancel_mono (h.map η)).mp (hz.trans zero_comp.symm)
  have hn := (homologyOfQ (B := B) (n : ℤ)).hom.naturality f
  change h.map (q.map f) ≫ _ = _ ≫ homologyMap f.hom (n : ℤ) at hn
  rw [hzero,zero_comp] at hn
  have hf : homologyMap f.hom (n : ℤ) = 0 :=
    (cancel_epi ((homologyOfQ (B := B) (n : ℤ)).hom.app (positiveComplex K))).mp (hn.symm.trans comp_zero.symm)
  change homologyMap (extendMap u N ≫ e.inv) (n : ℤ) = 0 at hf
  rw [homologyMap_comp] at hf
  have hu₀ : homologyMap (extendMap u N) (n : ℤ) = 0 :=
    (cancel_mono (homologyMap e.inv (n : ℤ))).mp (hf.trans zero_comp.symm)
  have hindex : N.f n = (n : ℤ) := by simp [N,ComplexShape.embeddingUpIntGE]
  have hN := extendHomologyIso_hom_naturality u N hindex
  rw [hu₀,zero_comp] at hN
  exact hu ((cancel_epi ((K.extendHomologyIso N hindex).hom)).mp
    (hN.symm.trans comp_zero.symm))

#print axioms positiveDerivedImage_homology_nonzero

end
end MumfordUpstream.PositiveCochainDerivedDirectImage
