import OAI.AlgebraicTopology.Sheaf.CohomologySection
import Mathlib.CategoryTheory.Sites.Abelian

/-! # Naturality of the canonical class map from sections to the cohomology sheaf -/

namespace MumfordUpstream.SectionCohomologyNaturality

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat
open OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev APr (X : TopCat.{0}) := X.Presheaf Ab
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev F (X : TopCat.{0}) := TopCat.Sheaf.forget Ab X
private abbrev S (X : TopCat.{0}) := presheafToSheaf (J X) Ab
private instance sheafify_additive (X : TopCat.{0}) : (S X).Additive :=
  presheafToSheaf_additive
private instance sheafify_zero (X : TopCat.{0}) : (S X).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive (S X)
private abbrev P (X : TopCat.{0}) := (F X).mapHomologicalComplex (.up ℤ)

variable (X : TopCat.{0}) {K L : CochainComplex (ASh X) ℤ} (f : K ⟶ L) (n : ℤ)

private abbrev p := homologyMap ((P X).map f) n
private abbrev e (T : CochainComplex (ASh X) ℤ) := sectionCohomologyPresheafSheafificationIso X T n

private theorem presheafSheafificationIso_naturality :
    (S X).map (p X f n) ≫ (e X n L).hom = (e X n K).hom ≫ homologyMap f n := by
  let S₀ := S X
  letI : S₀.PreservesZeroMorphisms := sheafify_zero X
  letI : PreservesFiniteLimits S₀ := inferInstanceAs (PreservesFiniteLimits (presheafToSheaf (J X) Ab))
  letI : PreservesFiniteColimits S₀ := inferInstanceAs (PreservesFiniteColimits (presheafToSheaf (J X) Ab))
  letI : S₀.PreservesHomology := inferInstance
  let a := ((P X).obj K).sc n
  let b := ((P X).obj L).sc n
  let m := (shortComplexFunctor _ _ n).map ((P X).map f)
  let g := S₀.mapHomologicalComplex (.up ℤ)
  let c := NatIso.mapHomologicalComplex (asIso (sheafificationAdjunction (J X) Ab).counit) (.up ℤ)
  let H := HomologicalComplex.homologyFunctor (ASh X) (.up ℤ) n
  have h₁ : S₀.map (p X f n) ≫ (b.mapHomologyIso S₀).inv =
      (a.mapHomologyIso S₀).inv ≫ H.map (g.map ((P X).map f)) :=
    ShortComplex.mapHomologyIso_inv_naturality m S₀
  have h₂ : H.map (g.map ((P X).map f)) ≫ H.map (c.hom.app L) = H.map (c.hom.app K) ≫ H.map f := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (c.hom.naturality f)
  change S₀.map (p X f n) ≫ ((b.mapHomologyIso S₀).inv ≫ H.map (c.hom.app L)) =
    ((a.mapHomologyIso S₀).inv ≫ H.map (c.hom.app K)) ≫ H.map f
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

private theorem sectionPresheafToSheaf_naturality :
    p X f n ≫ sectionCohomologyPresheafToSheaf X L n =
      sectionCohomologyPresheafToSheaf X K n ≫ (homologyMap f n).hom := by
  let u := toSheafify (J X) (sectionCohomologyPresheaf X K n)
  let v := toSheafify (J X) (sectionCohomologyPresheaf X L n)
  let g := (e X n L).hom.hom
  let h := (e X n K).hom.hom
  let a := (F X).map ((S X).map (p X f n))
  have hv : p X f n ≫ v = u ≫ a := toSheafify_naturality (J X) (p X f n)
  have hg : a ≫ g = h ≫ (homologyMap f n).hom :=
    congrArg ((F X).map) (presheafSheafificationIso_naturality X f n)
  change p X f n ≫ (v ≫ g) = (u ≫ h) ≫ (homologyMap f n).hom
  calc
    _ = (p X f n ≫ v) ≫ g := (Category.assoc _ _ _).symm
    _ = (u ≫ a) ≫ g := congrArg (· ≫ g) hv
    _ = u ≫ (a ≫ g) := Category.assoc _ _ _
    _ = u ≫ (h ≫ (homologyMap f n).hom) := congrArg (u ≫ ·) hg
    _ = _ := (Category.assoc _ _ _).symm

/-- Taking the cohomology class of a cocycle section commutes with maps of complexes. -/
theorem sectionCohomologyToSheafSection_naturality (U : Opens X) :
    homologyMap (((supportEvaluation X U).mapHomologicalComplex (.up ℤ)).map f) n ≫
      sectionCohomologyToSheafSection X L n U = sectionCohomologyToSheafSection X K n U ≫
        (homologyMap f n).hom.app (op U) := by
  let E := (evaluation (Opens X)ᵒᵖ Ab).obj (op U)
  let : E.Additive := ⟨by intros; rfl⟩
  let : E.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive E
  let : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits ((evaluation (Opens X)ᵒᵖ Ab).obj (op U)))
  let : PreservesFiniteColimits E := inferInstanceAs (PreservesFiniteColimits ((evaluation (Opens X)ᵒᵖ Ab).obj (op U)))
  let : E.PreservesHomology := inferInstance
  let a := (sectionCohomologyPresheafOnOpenIso X K n U).hom
  let b := (sectionCohomologyPresheafOnOpenIso X L n U).hom
  let g := homologyMap (((supportEvaluation X U).mapHomologicalComplex (.up ℤ)).map f) n
  let p₀ := sectionCohomologyPresheafToSheaf X K n
  let p₁ := sectionCohomologyPresheafToSheaf X L n
  let c := (homologyMap f n).hom.app (op U)
  have h₁ : g ≫ b = a ≫ (p X f n).app (op U) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map ((P X).map f)) E
  have h₂ : (p X f n).app (op U) ≫ p₁.app (op U) = p₀.app (op U) ≫ c :=
    congrArg (fun a => a.app (op U)) (sectionPresheafToSheaf_naturality X f n)
  change g ≫ (b ≫ p₁.app (op U)) = (a ≫ p₀.app (op U)) ≫ c
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

#print axioms sectionCohomologyToSheafSection_naturality

end

end MumfordUpstream.SectionCohomologyNaturality
