import MumfordUpstream.ManifoldSupportedDeRhamComparison
import OAI.Algebra.Homology.MapExtend

/-! The section model used for the supported comparison recovers
the actual supported singular sheaf complex. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

private abbrev C := ModuleCat.{0} ℂ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev Sh (X : TopCat.{0}) := X.Sheaf C
private abbrev emb := ComplexShape.embeddingUpNat
private abbrev shift := CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)

local instance nativeComplexHasSheafify (X : TopCat.{0}) : HasSheafify (J X) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance sheafForgetAdditive (X : TopCat.{0}) : (TopCat.Sheaf.forget C X).Additive where
  map_add := rfl

private abbrev sectionComplex (X : TopCat.{0}) (K : CochainComplex (Sh X) ℤ) :=
  (((TopCat.Sheaf.forget C X).mapHomologicalComplex (.up ℤ)).obj K).asFunctor

private def sheafModelSectionsIso {X : TopCat.{0}} (K : CochainComplex (Sh X) ℤ) :
    sheafModel (sectionComplex X K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => asIso ((sheafificationAdjunction (J X) C).counit.app (K.X n)))
    (by
      intro i j _
      exact ((sheafificationAdjunction (J X) C).counit.naturality (K.d i j)).symm)

private def sheafModelIso {X : TopCat.{0}} {P Q : X.Presheaf (CochainComplex C ℤ)} (e : P ≅ Q) :
    sheafModel P ≅ sheafModel Q :=
  ((presheafToSheaf (J X) C).mapHomologicalComplex (.up ℤ)).mapIso
    (HomologicalComplex.Hom.isoOfComponents
      (fun n => Functor.isoWhiskerRight e (HomologicalComplex.eval C (.up ℤ) n))
      (by
        intro i j _
        apply NatTrans.ext
        funext U
        exact (e.hom.app U).comm i j))

private abbrev supportedSingular (X : TopCat.{0}) (O : Opens X) :=
  supportedSingularSheafComplex (ModuleCat.of ℂ ℂ) X O

/-- The actual supported singular sheaf, extended by zero to integer
degrees and shifted to the convention of the restriction cone. -/
def nativeSupportedShiftedComplex {X : TopCat.{0}} (O : Opens X) :
    CochainComplex (Sh X) ℤ :=
  ((supportedSingular X O).extend emb)⟦(1 : ℤ)⟧

private abbrev evaluate (X : TopCat.{0}) (U : (Opens X)ᵒᵖ) : Sh X ⥤ C :=
  TopCat.Sheaf.forget C X ⋙ (CategoryTheory.evaluation (Opens X)ᵒᵖ C).obj U

local instance evaluateAdditive (X : TopCat.{0}) (U : (Opens X)ᵒᵖ) : (evaluate X U).Additive where
  map_add := rfl

private def supportSectionsIsoAt {X : TopCat.{0}} (O : Opens X) (U : (Opens X)ᵒᵖ) :
    (sectionComplex X (nativeSupportedShiftedComplex O)).obj U ≅
      (supportedShiftedPresheafOn O).obj U :=
  (((evaluate X U).mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).app
    ((supportedSingular X O).extend emb) ≪≫
      shift.mapIso (mapExtendCanonicalIso (evaluate X U) (supportedSingular X O) emb)

private def supportSectionsIso {X : TopCat.{0}} (O : Opens X) :
    sectionComplex X (nativeSupportedShiftedComplex O) ≅ supportedShiftedPresheafOn O :=
  NatIso.ofComponents (supportSectionsIsoAt O) (by
    intro U V i
    let a : evaluate X U ⟶ evaluate X V :=
      { app := fun F => F.obj.map i
        naturality := fun _ _ f => (f.hom.naturality i).symm }
    have h := mapExtendCanonicalIso_natTrans (evaluate X U) (supportedSingular X O) emb a
    apply HomologicalComplex.Hom.ext
    funext n
    have hn := congrArg (fun f => f.f (n + 1)) h
    simp only [HomologicalComplex.comp_f] at hn
    have hU : (((((evaluate X U).mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).app
        ((supportedSingular X O).extend emb)).hom).f n = 𝟙 _ := rfl
    have hV : (((((evaluate X V).mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).app
        ((supportedSingular X O).extend emb)).hom).f n = 𝟙 _ := rfl
    simp only [supportSectionsIsoAt, HomologicalComplex.comp_f, Iso.trans_hom, Functor.mapIso_hom,
      hU, hV, CochainComplex.shiftFunctor_map_f']
    change ((NatTrans.mapHomologicalComplex a (.up ℤ)).app
        ((supportedSingular X O).extend emb)).f (n+1) ≫
        (𝟙 _ ≫ (mapExtendCanonicalIso (evaluate X V) (supportedSingular X O) emb).hom.f (n+1)) =
      (𝟙 _ ≫ (mapExtendCanonicalIso (evaluate X U) (supportedSingular X O) emb).hom.f (n+1)) ≫
        (HomologicalComplex.extendMap
          ((NatTrans.mapHomologicalComplex a (.up ℕ)).app (supportedSingular X O)) emb).f (n+1)
    simpa only [Category.id_comp] using hn)

/-- Sheafifying the supported-section model recovers the actual
supported singular sheaf in its literal cochain complex. -/
def sheafModel_nativeSupportedShiftedIso {X : TopCat.{0}} (O : Opens X) :
    sheafModel (supportedShiftedPresheafOn O) ≅ nativeSupportedShiftedComplex O :=
  (sheafModelIso (supportSectionsIso O)).symm ≪≫ sheafModelSectionsIso (nativeSupportedShiftedComplex O)

#print axioms sheafModel_nativeSupportedShiftedIso

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SecondCountableTopology M]

local instance supportedAmbientHasDerived : HasDerivedCategory (Sh (TopCat.of M)) :=
  HasDerivedCategory.standard _

/-- The global sectionwise comparison lands in the literal native
singular sheaf with support in the closed complement of the open. -/
def manifoldSupportedDeRhamNativeBettiIso (O : Opens M) :
    (DerivedCategory.Q (C := Sh (TopCat.of M))).obj (sheafModel (manifoldDeRhamConePresheaf E M O)) ≅
    (DerivedCategory.Q (C := Sh (TopCat.of M))).obj (nativeSupportedShiftedComplex (X := TopCat.of M) O) :=
  manifoldSupportedDerivedDeRhamBettiIso E M O ≪≫
    (DerivedCategory.Q (C := Sh (TopCat.of M))).mapIso
      (sheafModel_nativeSupportedShiftedIso (X := TopCat.of M) O)

#print axioms manifoldSupportedDeRhamNativeBettiIso

end
end MumfordUpstream.RelativeOpenDeRhamCone
