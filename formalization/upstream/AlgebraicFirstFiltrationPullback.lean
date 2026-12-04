import MumfordUpstream.AlgebraicFirstFiltrationRepresentatives
import MumfordUpstream.AlgebraicOneFormPullback
import OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.TruncatedPullback
import OAI.AlgebraicGeometry.Comparison.Betti.SectionsPullbackNormalization

/-! Degree-one normalization of the canonical pullback on the actual
algebraic filtration. -/

namespace MumfordUpstream.AlgebraicFirstFiltrationRepresentatives

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD.HodgeFiltration
open OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeTruncationTerm.HodgeTruncationFactor
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev A (X : Over ProjectiveSpace.complexBase) := Algebraic.Sheaves.constantComplexSheaf X
private abbrev T (X : Over ProjectiveSpace.complexBase) := algebraicTruncationComplexInt X 1
private abbrev L (X : Over ProjectiveSpace.complexBase) := Algebraic.Sheaves.algebraicDeRhamSheafComplex X

variable {X Y : Over ProjectiveSpace.complexBase} (f : X ⟶ Y)

def firstTruncationGlobalSectionEquiv (X : Over ProjectiveSpace.complexBase) :
    (A X ⟶ (T X).X 1) ≃ₗ[ℂ] ((L X).X 1).obj.obj (op ⊤) :=
  (Linear.homCongr ℂ (Iso.refl (A X)) (firstTruncationFormIso X)).trans
    (ConstantSheafSections.constantHomSectionsLinearEquiv ((L X).X 1))

private theorem firstTruncationGlobalSectionEquiv_apply
    (X : Over ProjectiveSpace.complexBase) (u : A X ⟶ (T X).X 1) :
    firstTruncationGlobalSectionEquiv X u = ConstantSheafSections.constantHomSectionsLinearEquiv ((L X).X 1)
      (u ≫ (firstTruncationFormIso X).hom) := by
  change ConstantSheafSections.constantHomSectionsLinearEquiv ((L X).X 1)
    ((𝟙 _ ≫ u) ≫ (firstTruncationFormIso X).hom) = _
  rw [Category.id_comp]

/-- The representative-level pullback comes from the exact inverse image
and the actual integer-indexed truncation map. -/
def firstTruncationRepresentativePullback (u : A Y ⟶ (T Y).X 1) : A X ⟶ (T X).X 1 :=
  (Algebraic.Sheaves.inverseImageConstantIso f).inv ≫
    (Algebraic.Sheaves.inverseImage f).map u ≫ (Algebraic.TruncatedPullback.algebraicTruncatedPullbackInt f 1).f 1

theorem firstTruncationRepresentativePullback_closed (u : A Y ⟶ (T Y).X 1)
    (hu : u ≫ (T Y).d 1 2 = 0) :
    firstTruncationRepresentativePullback f u ≫ (T X).d 1 2 = 0 := by
  let G := Algebraic.Sheaves.inverseImage f
  let t := Algebraic.TruncatedPullback.algebraicTruncatedPullbackInt f 1
  have ht : t.f 1 ≫ (T X).d 1 2 = G.map ((T Y).d 1 2) ≫ t.f 2 := t.comm 1 2
  change _ ≫ G.map u ≫ t.f 1 ≫ (T X).d 1 2 = _
  rw [ht, ← G.map_comp_assoc, hu, G.map_zero]
  simp

private theorem firstTruncationPullback_formIso :
    (Algebraic.TruncatedPullback.algebraicTruncatedPullbackInt f 1).f 1 ≫
      (firstTruncationFormIso X).hom =
    (Algebraic.Sheaves.inverseImage f).map (firstTruncationFormIso Y).hom ≫
      (Sheaf.CochainPullback.deRhamSheafPullback f).f 1 := by
  let G := Algebraic.Sheaves.inverseImage f
  let e := ComplexShape.embeddingUpIntGE 0
  let LY := brutal (L Y) 1
  let LX := brutal (L X) 1
  let q := Sheaf.CochainPullback.deRhamSheafPullback f
  let t := mappedFactor 1 G (L Y) q
  let a := (Complex.Extension.mapExtendIso G e LY).hom
  have h₁ : e.f (1 : ℕ) = (1 : ℤ) := rfl
  let ix := LX.extendXIso e h₁
  let iy := LY.extendXIso e h₁
  let ig := ((G.mapHomologicalComplex (.up ℕ)).obj LY).extendXIso e h₁
  let rx := BrutalComplexMap.Hodge.brutalRetainedTermIso (L X) 1 1 (by decide)
  let ry := BrutalComplexMap.Hodge.brutalRetainedTermIso (L Y) 1 1 (by decide)
  have ht := congrArg (fun k => k.f 1) (mappedFactor_inclusion 1 G (L Y) q)
  change t.f 1 ≫ inclusionTerm (L X) 1 1 = G.map (inclusionTerm (L Y) 1 1) ≫ q.f 1 at ht
  rw [← BrutalComplexMap.Hodge.brutalRetainedTermIso_inclusion (L X) 1 1 (by decide),
    ← BrutalComplexMap.Hodge.brutalRetainedTermIso_inclusion (L Y) 1 1 (by decide)] at ht
  change t.f 1 ≫ rx.hom = G.map ry.hom ≫ q.f 1 at ht
  have ha : a.f 1 ≫ ig.hom = G.map iy.hom := by
    have h' {j : Option ℕ} (hj : j = some 1) :
        (Complex.Extension.mapXIso G LY j).hom ≫
            (HomologicalComplex.extend.XIso ((G.mapHomologicalComplex (.up ℕ)).obj LY) hj).hom =
          G.map (HomologicalComplex.extend.XIso LY hj).hom := by
      subst j
      simp [Complex.Extension.mapXIso, HomologicalComplex.extend.XIso]
    exact h' (e.r_eq_some h₁)
  have he : (HomologicalComplex.extendMap t e).f 1 = ig.hom ≫ t.f 1 ≫ ix.inv :=
    HomologicalComplex.extendMap_f t e h₁
  change (a.f 1 ≫ (HomologicalComplex.extendMap t e).f 1) ≫ ix.hom ≫ rx.hom =
    G.map (iy.hom ≫ ry.hom) ≫ q.f 1
  erw [he, G.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [ht]
  simp only [← Category.assoc, ha]

/-- Restriction from a representative of the algebraic filtration to its
global one-form commutes with the genuine pullback of that form. -/
theorem firstTruncationRepresentativePullback_globalSection (u : A Y ⟶ (T Y).X 1) :
    firstTruncationGlobalSectionEquiv X (firstTruncationRepresentativePullback f u) =
      MumfordUpstream.AlgebraicOneFormPullback.pullback f ⊤ (firstTruncationGlobalSectionEquiv Y u) := by
  let G := Algebraic.Sheaves.inverseImage f
  let v := u ≫ (firstTruncationFormIso Y).hom
  let c := (Algebraic.Sheaves.inverseImageConstantIso f).inv
  let q := Sheaf.CochainPullback.deRhamSheafPullback f
  have hv : firstTruncationRepresentativePullback f u ≫ (firstTruncationFormIso X).hom =
      (c ≫ G.map v) ≫ q.f 1 := by
    unfold firstTruncationRepresentativePullback
    simp only [Category.assoc, firstTruncationPullback_formIso, v, G.map_comp]
    rfl
  rw [firstTruncationGlobalSectionEquiv_apply, firstTruncationGlobalSectionEquiv_apply, hv,
    ConstantSheafSections.constantHomSectionsLinearEquiv_naturality]
  have hg := SectionsPullbackNormalization.constantHomSectionsLinearEquiv_pullback f.left.base ((L Y).X 1) v
  change ConstantSheafSections.constantHomSectionsLinearEquiv (G.obj ((L Y).X 1)) (c ≫ G.map v) = _ at hg
  rw [hg]
  let d := Sheaf.CochainPullback.deRhamSheafDirectImage f
  let adj := Sheaf.CochainPullback.imageComplexAdjunction f
  have h : adj.unit.app (L Y) ≫
      ((Algebraic.Sheaves.directImage f).mapHomologicalComplex (.up ℕ)).map q = d :=
    (adj.homEquiv_unit (L Y) (L X) q).symm.trans ((adj.homEquiv (L Y) (L X)).apply_symm_apply d)
  exact congrArg (fun k => (k.f 1).hom.app (op ⊤)
    (ConstantSheafSections.constantHomSectionsLinearEquiv ((L Y).X 1) v)) h

#print axioms firstTruncationRepresentativePullback_closed
#print axioms firstTruncationRepresentativePullback_globalSection

end

end MumfordUpstream.AlgebraicFirstFiltrationRepresentatives
