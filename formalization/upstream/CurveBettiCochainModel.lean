import MumfordUpstream.RationalOpenCochainComparison
import Mumford.CurveDerivedStalk

/-! # A single cochain model for the rational higher direct image -/

namespace MumfordUpstream.CurveBettiCochainModel

open CategoryTheory Limits Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open Mumford.RationalOpenCochainComparison
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

variable {X S : TopCat.{0}} (f : X ⟶ S)

private def prepend : X.Presheaf Coeff ⥤ S.Presheaf Coeff :=
  (Functor.whiskeringLeft (Opens S)ᵒᵖ (Opens X)ᵒᵖ Coeff).obj (Opens.map f).op

local instance : (prepend f).Additive where
  map_add := rfl

/-- The complex assigning the singular cochains of the actual inverse image
to each open in the base. Its restrictions are literal Betti pullbacks. -/
def bettiPresheafComplex : CochainComplex (S.Presheaf Coeff) ℕ :=
  ((prepend f).mapHomologicalComplex (.up ℕ)).obj (singularPresheafComplex Q X)

private abbrev pushed : RationalSheaves X ⥤ RationalSheaves S := rationalSheafPushforward f
local instance : (pushed f).Additive where
  map_add := rfl

private abbrev underlying : RationalSheaves X ⥤ S.Presheaf Coeff :=
  pushed f ⋙ TopCat.Sheaf.forget Coeff S

local instance : (underlying f).Additive where
  map_add := rfl

private abbrev injectivePresheafComplex (I : InjectiveResolution (constantRationalSheaf X)) :=
  ((underlying f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex

variable [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]
  (I : InjectiveResolution (constantRationalSheaf X))

/-- The comparisons on every inverse image assemble before taking
cohomology into a single genuine comparison of complexes on the base. -/
def toInjectivePresheaf : bettiPresheafComplex f ⟶ injectivePresheafComplex f I where
  f n :=
    { app := fun U => (openToInjective I ((Opens.map f).obj U.unop)).f n
      naturality := fun U V i => by
        exact congrArg (fun a => a.f n) (openToInjective_naturality I ((Opens.map f).map i.unop)) }
  comm' i j hij := by
    apply NatTrans.ext
    funext U
    exact (openToInjective I ((Opens.map f).obj U.unop)).comm i j

/-- The single comparison is a quasi-isomorphism of presheaf complexes,
proved objectwise on all actual opens. -/
theorem toInjectivePresheaf_quasiIso [MetrizableSpace X] : QuasiIso (toInjectivePresheaf f I) := by
  apply (HomologicalComplex.quasiIso_iff_evaluation _).2
  intro U
  change QuasiIso (openToInjective I ((Opens.map f).obj U.unop))
  exact openToInjective_quasiIso I _

private abbrev F := presheafToSheaf (Opens.grothendieckTopology S) Coeff

local instance bettiSheafificationAdditive (S : TopCat.{0}) :
    (presheafToSheaf (Opens.grothendieckTopology S) Coeff).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Sheafifying the actual preimage cochains gives a complex of rational
sheaves on the base. -/
def bettiSheafComplex : CochainComplex (RationalSheaves S) ℕ :=
  ((F (S := S)).mapHomologicalComplex (.up ℕ)).obj (bettiPresheafComplex f)

/-- The degreewise sheafification of the exact comparison. -/
def toInjectiveSheaf : bettiSheafComplex f ⟶
    ((F (S := S)).mapHomologicalComplex (.up ℕ)).obj (injectivePresheafComplex f I) :=
  ((F (S := S)).mapHomologicalComplex (.up ℕ)).map (toInjectivePresheaf f I)

theorem toInjectiveSheaf_quasiIso [MetrizableSpace X] : QuasiIso (toInjectiveSheaf f I) := by
  let : QuasiIso (toInjectivePresheaf f I) := toInjectivePresheaf_quasiIso f I
  let : (F (S := S)).Additive := bettiSheafificationAdditive S
  let : PreservesFiniteLimits (F (S := S)) :=
    inferInstanceAs (PreservesFiniteLimits (presheafToSheaf (Opens.grothendieckTopology S) Coeff))
  let : PreservesFiniteColimits (F (S := S)) :=
    inferInstanceAs (PreservesFiniteColimits (presheafToSheaf (Opens.grothendieckTopology S) Coeff))
  let : (F (S := S)).PreservesHomology := inferInstance
  exact HomologicalComplex.quasiIso_map_of_preservesHomology (toInjectivePresheaf f I) (F (S := S))

private abbrev E := ComplexShape.embeddingUpNat

private abbrev plus {A : Type*} [Category A] [HasZeroObject A] [Preadditive A] (L : CochainComplex A ℕ) :
    CochainComplex.Plus A :=
  ⟨L.extend E, ⟨0, inferInstance⟩⟩

/-- The actual cochain complex on the base as a bounded-below derived
object. -/
def bettiPlusComplex : CochainComplex.Plus (RationalSheaves S) := plus (bettiSheafComplex f)

def bettiDerivedObject : DerivedCategory.Plus (RationalSheaves S) :=
  DerivedCategory.Plus.Q.obj (bettiPlusComplex f)

private def untwistSheafification :
    ((F (S := S)).mapHomologicalComplex (.up ℕ)).obj (injectivePresheafComplex f I) ≅
      ((pushed f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex := by
  let e := @asIso _ _ _ _ (sheafificationAdjunction (Opens.grothendieckTopology S) Coeff).counit
    (sheafification_reflective (J := Opens.grothendieckTopology S) (D := Coeff))
  exact (NatIso.mapHomologicalComplex e (.up ℕ)).app
    (((pushed f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex)

/-- The map of sheaf complexes used for the native derived comparison. -/
def bettiToPushModel : bettiSheafComplex f ⟶ ((pushed f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex :=
  toInjectiveSheaf f I ≫ (untwistSheafification f I).hom

theorem bettiToPushModel_quasiIso [MetrizableSpace X] : QuasiIso (bettiToPushModel f I) := by
  let : QuasiIso (toInjectiveSheaf f I) := toInjectiveSheaf_quasiIso f I
  exact quasiIso_comp _ _

/-- On every open, the sheafification unit followed by the native map
to the fixed injective model equals the original cochain comparison. -/
theorem bettiToPushModel_on_open (U : Opens S) (n : ℕ) :
    (toSheafify (Opens.grothendieckTopology S) ((bettiPresheafComplex f).X n)).app (op U) ≫
      ((bettiToPushModel f I).f n).1.app (op U) =
    (openToInjective I ((Opens.map f).obj U)).f n := by
  let J := Opens.grothendieckTopology S
  let a := (toInjectivePresheaf f I).f n
  let Y := ((pushed f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let c := (sheafificationAdjunction J Coeff).counit.app (Y.X n)
  let G := TopCat.Sheaf.forget Coeff S
  let η := (sheafificationAdjunction J Coeff).unit
  have h₁ : η.app ((bettiPresheafComplex f).X n) ≫ G.map ((F (S := S)).map a) =
      a ≫ η.app (G.obj (Y.X n)) := (η.naturality a).symm
  have h₂ : η.app (G.obj (Y.X n)) ≫ G.map c = 𝟙 (G.obj (Y.X n)) :=
    (sheafificationAdjunction J Coeff).right_triangle_components (Y.X n)
  have hh : η.app ((bettiPresheafComplex f).X n) ≫
      G.map ((F (S := S)).map a) ≫ G.map c = a := by
    rw [← Category.assoc, h₁, Category.assoc, h₂]
    exact Category.comp_id a
  exact NatTrans.congr_app hh (op U)

/-- Singular cochains on the actual inverse image send a cochain to its
sections in the sheafified preimage complex. -/
def bettiSectionMap (U : Opens S) :
    (OAI.AlgebraicTopology.Cohomology.Singular.Basic.singularCochains Q (TopCat.of ((Opens.map f).obj U))) ⟶
      ((rationalSheafSections U).mapHomologicalComplex (.up ℕ)).obj (bettiSheafComplex f) where
  f n := (toSheafify (Opens.grothendieckTopology S) ((bettiPresheafComplex f).X n)).app (op U)
  comm' n m rel := by
    let η := (sheafificationAdjunction (Opens.grothendieckTopology S) Coeff).unit
    exact (NatTrans.congr_app (η.naturality ((bettiPresheafComplex f).d n m)) (op U)).symm

/-- The exact comparison of the two cochain complexes on an open. -/
theorem bettiSectionMap_toPushModel (U : Opens S) :
    bettiSectionMap f U ≫ ((rationalSheafSections U).mapHomologicalComplex (.up ℕ)).map
        (bettiToPushModel f I) = openToInjective I ((Opens.map f).obj U) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact bettiToPushModel_on_open f I U n

private abbrev modelNat := ((pushed f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex

private def modelExtendIso : plus (modelNat f I) ≅ pushedComplex f (ofInjectiveResolution X I) :=
  let h := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso
    (pushed f) I.cocomplex E
  (CochainComplex.Plus.ι (RationalSheaves S)).preimageIso h.symm

/-- The degreewise comparison followed by the exact identification of
the extended injective complex. -/
def bettiToPushComplex : bettiPlusComplex f ⟶ pushedComplex f (ofInjectiveResolution X I) :=
  (show bettiPlusComplex f ⟶ plus (modelNat f I) from ⟨HomologicalComplex.extendMap (bettiToPushModel f I) E⟩) ≫
    (modelExtendIso f I).hom

/-- One quasi-isomorphism of the actual cochain model on the base
identifies it with the native bounded-below derived pushforward. -/
def bettiDerivedImageIso [MetrizableSpace X] :
    bettiDerivedObject f ≅ directImageConstant f := by
  let C := ((pushed f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let u := bettiToPushModel f I
  let : QuasiIso u := bettiToPushModel_quasiIso f I
  let : QuasiIso (HomologicalComplex.extendMap u E) :=
    (HomologicalComplex.quasiIso_extendMap_iff u E).mpr inferInstance
  let v : plus (bettiSheafComplex f) ⟶ plus C := ⟨HomologicalComplex.extendMap u E⟩
  let : QuasiIso v.hom := inferInstance
  let v' := DerivedCategory.Plus.Q.map v
  let e := DerivedCategory.Plus.QCompιIso (RationalSheaves S)
  let : IsIso v' := by
    let J := DerivedCategory.Plus.ι (C := RationalSheaves S)
    have h : J.map v' = e.hom.app (plus (bettiSheafComplex f)) ≫ DerivedCategory.Q.map v.hom ≫
        e.inv.app (plus C) := by
      have h' := e.hom.naturality v
      change J.map v' ≫ e.hom.app (plus C) =
        e.hom.app (plus (bettiSheafComplex f)) ≫ DerivedCategory.Q.map v.hom at h'
      calc
        J.map v' = J.map v' ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = (J.map v' ≫ (e.app (plus C)).hom) ≫ (e.app (plus C)).inv := by
          rw [Category.assoc, (e.app (plus C)).hom_inv_id]
          rfl
        _ = _ := by
          change (J.map v' ≫ e.hom.app (plus C)) ≫ e.inv.app (plus C) = _
          rw [h', Category.assoc]
    let : IsIso (J.map v') := by rw [h]; infer_instance
    exact isIso_of_reflects_iso v' J
  let w := modelExtendIso f I
  exact asIso v' ≪≫ DerivedCategory.Plus.Q.mapIso w ≪≫
    pushedComplexIso f (ofInjectiveResolution X I)

/-- The derived comparison is induced by the specified comparison of
complexes, followed by the native derived direct-image unit. -/
theorem bettiDerivedImageIso_hom [MetrizableSpace X] :
    (bettiDerivedImageIso f I).hom = DerivedCategory.Plus.Q.map (bettiToPushComplex f I) ≫
      (pushedComplexIso f (ofInjectiveResolution X I)).hom := by
  unfold bettiToPushComplex
  rw [Functor.map_comp]
  simp only [Category.assoc] <;> rfl

#print axioms toInjectivePresheaf_quasiIso
#print axioms toInjectiveSheaf_quasiIso
#print axioms bettiSectionMap_toPushModel
#print axioms bettiDerivedImageIso
#print axioms bettiDerivedImageIso_hom

end

end MumfordUpstream.CurveBettiCochainModel
