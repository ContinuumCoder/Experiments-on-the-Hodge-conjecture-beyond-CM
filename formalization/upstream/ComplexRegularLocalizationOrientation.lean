import MumfordUpstream.ComplexLocalizationPurity
import MumfordUpstream.ComplexRegularSupportLine

/-! The positive regular orientation of ordinary complex localization
is induced by the actual normal class on the closed divisor. -/

namespace MumfordUpstream.ComplexRegularSupportLine

open CategoryTheory TopologicalSpace Opposite
open Mumford.SingleDegreeNormalization
open MumfordUpstream.FieldConstantSheafOrientation
open MumfordUpstream.ComplexLocalizationPurity MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.ComplexSingularSupportDerived
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev C := ModuleCat.{0} ℂ
private abbrev Q := ModuleCat.of ℂ ℂ
private abbrev A (X : TopCat.{0}) := X.Sheaf AddCommGrpCat.{0}
local instance ambientComplexDerived (X : TopCat.{0}) : HasDerivedCategory (A X) :=
  HasDerivedCategory.standard _
private abbrev H (X : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (A X) 1
private abbrev S (X : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (A X) 1
private abbrev J (X : TopCat.{0}) := singleCohomologyIso (A X) 1

variable {D X : TopCat.{0}} [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (i : D ⟶ X) (hi : Topology.IsClosedEmbedding i) (U : Opens X)
  (hU : (U : Set X) = (Set.range i)ᶜ)

private abbrev P := relativeCohomologyPresheaf Q X (U : Set X) 2
private abbrev L := (sheafForget X).obj ((TopCat.Sheaf.pushforward C i).obj (fieldConstantSheaf ℂ D))
private abbrev T := (ordinaryLocalizationTriangle X U).obj₃
private abbrev B := (relativeSupportComplex X U).obj

variable (θ : (P U).obj (op ⊤)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (N : ∀ y : D, Nonempty (ImmersionNormalPair E ℂ i y))
  (hθ : ∀ y : D, (P U).germ ⊤ (i y) (by trivial) θ ≠ 0)

def regularComplexInjectiveOrientationIso : L i ≅ (B U).homology 2 :=
  (sheafForget X).mapIso (regularComplexOrientationLineIso i hi U hU θ N hθ) ≪≫
    complexSingularSupportedCohomologyIso X U 2

/-- The orientation arrow from the shifted complex constants on the
divisor to the third object of ordinary localization. -/
def regularComplexLocalizationOrientation :
    (S X).obj (L i) ≅ T U := by
  have h := ordinaryLocalizationCone_pure_for_normal_line X i U hU N
  let : (T U).IsLE 1 := h.1
  let : (T U).IsGE 1 := h.2
  exact (ordinaryLocalizationOrientationIso X U (L i)
    (regularComplexInjectiveOrientationIso i hi U hU θ N hθ).symm).symm

theorem regularComplexLocalizationOrientation_homology :
    (J X).inv.app (L i) ≫ (H X).map (regularComplexLocalizationOrientation i hi U hU θ N hθ).hom ≫
      (ordinaryLocalizationDegreeOneIso X U).hom =
    (regularComplexInjectiveOrientationIso i hi U hU θ N hθ).hom := by
  let e := regularComplexInjectiveOrientationIso i hi U hU θ N hθ
  let p := ordinaryLocalizationDegreeOneIso X U
  have h := ordinaryLocalizationCone_pure_for_normal_line X i U hU N
  let : (T U).IsLE 1 := h.1
  let : (T U).IsGE 1 := h.2
  let a := ordinaryLocalizationOrientationIso X U (L i) e.symm
  let b := (J X).app (L i)
  let c := (H X).mapIso a
  have ha : c.hom ≫ b.hom = p.hom ≫ e.inv :=
    ordinaryLocalizationOrientationIso_normalized X U (L i) e.symm
  change b.inv ≫ c.inv ≫ p.hom = e.hom
  apply (cancel_mono e.inv).mp
  calc
    _ = b.inv ≫ c.inv ≫ p.hom ≫ e.inv := by simp only [Category.assoc]
    _ = b.inv ≫ c.inv ≫ c.hom ≫ b.hom :=
      congrArg (fun k => b.inv ≫ c.inv ≫ k) ha.symm
    _ = e.hom ≫ e.inv := by
      rw [c.inv_hom_id_assoc,b.inv_hom_id,e.hom_inv_id]
      rfl

#print axioms regularComplexLocalizationOrientation_homology

end
end MumfordUpstream.ComplexRegularSupportLine
