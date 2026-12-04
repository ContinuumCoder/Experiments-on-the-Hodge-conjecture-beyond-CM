import MumfordUpstream.MapExtendHomologyCompatibility
import OAI.AlgebraicTopology.Cohomology.Singular.Stalk

/-! Evaluating the cohomology of an extended complex of presheaves
commutes with the exact comparison on the original natural degrees. -/

namespace MumfordUpstream.PresheafExtensionSectionHomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open MumfordUpstream.MapExtendHomologyCompatibility

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev E := ComplexShape.embeddingUpNat
private abbrev Q := ModuleCat.{0} ℚ
private abbrev ev {X : TopCat.{0}} (V : Opens X) : X.Presheaf Q ⥤ Q :=
  (evaluation (Opens X)ᵒᵖ Q).obj (op V)

local instance {X : TopCat.{0}} (V : Opens X) : (ev V).Additive where map_add := rfl
local instance {X : TopCat.{0}} (V : Opens X) : PreservesFiniteLimits (ev V) :=
  inferInstanceAs (PreservesFiniteLimits ((evaluation (Opens X)ᵒᵖ Q).obj (op V)))
local instance {X : TopCat.{0}} (V : Opens X) : PreservesFiniteColimits (ev V) :=
  inferInstanceAs (PreservesFiniteColimits ((evaluation (Opens X)ᵒᵖ Q).obj (op V)))

variable {X : TopCat.{0}} (V : Opens X) {C : Type*} [Category* C] [Abelian C]
  (F : C ⥤ X.Presheaf Q) [F.Additive] (K : CochainComplex C ℕ) (n : ℕ)

private abbrev A := (F.mapHomologicalComplex (.up ℕ)).obj K
private abbrev B := (F.mapHomologicalComplex (.up ℤ)).obj (K.extend E)
private abbrev M := ((F ⋙ ev V).mapHomologicalComplex (.up ℕ)).obj K
private abbrev h := (show E.f n = (n : ℤ) from rfl)

theorem extendSectionHomology_normalized :
    (((A F K).sc n).mapHomologyIso (ev V)).hom ≫
      (ev V).map ((A F K).extendHomologyIso E (h n)).inv ≫
      (ev V).map (homologyMap (mapExtendCanonicalIso F K E).inv (n : ℤ)) ≫
      (((B F K).sc (n : ℤ)).mapHomologyIso (ev V)).inv =
    ((M V F K).extendHomologyIso E (h n)).inv ≫
      homologyMap (mapExtendCanonicalIso (F ⋙ ev V) K E).inv (n : ℤ) := by
  let b := (B F K).sc (n : ℤ)
  let a := (A F K).sc n
  let e := (A F K).extendHomologyIso E (h n)
  let j := mapExtendCanonicalIso F K E
  let jV := mapExtendCanonicalIso (F ⋙ ev V) K E
  let eV := (M V F K).extendHomologyIso E (h n)
  let V₀ := ev V
  let H := HomologicalComplex.homologyFunctor Q (.up ℤ) (n : ℤ)
  let w := H.mapIso jV ≪≫ eV
  have hN := ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor (X.Presheaf Q) (.up ℤ) (n : ℤ)).map j.hom) V₀
  have hM := mapExtend_homology V₀ (A F K) E (h n)
  have hJ := mapExtendCanonicalIso_composition F K E V₀
  have hB : w.hom ≫ (a.mapHomologyIso V₀).hom =
      (b.mapHomologyIso V₀).hom ≫ V₀.map (homologyMap j.hom (n : ℤ)) ≫ V₀.map e.hom := by
    let s := mapExtendCanonicalIso V₀ (A F K) E
    let d₀ := ((V₀.mapHomologicalComplex (.up ℤ)).map j.hom)
    let h₀ := homologyMap d₀ (n : ℤ)
    let m₀ := (((A F K).extend E).sc (n : ℤ)).mapHomologyIso V₀
    have h' : homologyMap s.hom (n : ℤ) ≫ eV.hom ≫ (a.mapHomologyIso V₀).hom = m₀.hom ≫ V₀.map e.hom := hM
    calc
      _ = homologyMap (d₀ ≫ s.hom) (n : ℤ) ≫ eV.hom ≫ (a.mapHomologyIso V₀).hom :=
        congrArg (fun z => homologyMap z (n : ℤ) ≫ eV.hom ≫ (a.mapHomologyIso V₀).hom) hJ.symm
      _ = h₀ ≫ (homologyMap s.hom (n : ℤ) ≫ eV.hom ≫ (a.mapHomologyIso V₀).hom) := by
        rw [homologyMap_comp, Category.assoc]
      _ = h₀ ≫ (m₀.hom ≫ V₀.map e.hom) := congrArg (h₀ ≫ ·) h'
      _ = _ := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ V₀.map e.hom) hN).trans (Category.assoc _ _ _))
  let m := b.mapHomologyIso V₀
  let z := a.mapHomologyIso V₀
  let q := V₀.mapIso (homologyMapIso j (n : ℤ))
  let d := V₀.mapIso e
  have hEq : w.hom ≫ z.hom = m.hom ≫ q.hom ≫ d.hom := hB
  have hInv : w.inv ≫ (m.hom ≫ q.hom ≫ d.hom) = z.hom := by rw [← hEq, w.inv_hom_id_assoc]
  change z.hom ≫ d.inv ≫ q.inv ≫ m.inv = w.inv
  apply (cancel_mono (m.hom ≫ q.hom ≫ d.hom)).mp
  rw [hInv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact (congrArg (z.hom ≫ ·) d.inv_hom_id).trans (Category.comp_id _)

#print axioms extendSectionHomology_normalized

end
end MumfordUpstream.PresheafExtensionSectionHomology
