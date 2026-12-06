import MumfordUpstream.ComplexRegularSupportLine
import Mumford.SingleDegreeNormalization

/-! The positive normal orientation exists already in the derived
category of sheaves of complex vector spaces. -/

namespace MumfordUpstream.ComplexRegularSupportLine

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open Mumford.SingleDegreeNormalization Mumford.CurveDerivedPushforward
open MumfordUpstream.ComplexRelativeSupportSheaf MumfordUpstream.FieldConstantSheafOrientation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev C := ModuleCat.{0} ℂ
private abbrev k := ModuleCat.of ℂ ℂ
private abbrev A (X : TopCat.{0}) := X.Sheaf C
private abbrev E := ComplexShape.embeddingUpNat

local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev H (X : TopCat.{0}) (j : ℤ) := DerivedCategory.Plus.homologyFunctor (A X) j
private abbrev F (X : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (A X) 2

variable {D X : TopCat.{0}} [MetrizableSpace X] (i : D ⟶ X) (U : Opens X)

private abbrev S := supportedSingularSheafComplex k X U
private abbrev L := (TopCat.Sheaf.pushforward C i).obj (fieldConstantSheaf ℂ D)
private abbrev P := relativeCohomologyPresheaf k X (U : Set X) 2

/-- The actual complex-vector-space supported singular cochain model. -/
def regularComplexModuleSupport : CochainComplex.Plus (A X) := ⟨(S U).extend E,⟨0,inferInstance⟩⟩

def regularComplexModuleSupport_homology (n : ℕ) :
    (H X (n : ℤ)).obj ((Q X).obj (regularComplexModuleSupport U)) ≅ (S U).homology n :=
  (DerivedCategory.homologyFunctorFactors (A X) (n : ℤ)).app (regularComplexModuleSupport U).obj ≪≫
    (S U).extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl

variable (hU : (U : Set X) = (Set.range i)ᶜ)
  (N : ∀ x : D, ∃ (E₀ : Type) (_ : NormedAddCommGroup E₀) (_ : NormedSpace ℝ E₀),
    Nonempty (ImmersionNormalPair E₀ ℂ i x))

include hU N in
private theorem regularComplexModuleSupport_homology_isZero (n : ℤ) (hn : n ≠ 2) :
    IsZero ((H X n).obj ((Q X).obj (regularComplexModuleSupport U))) := by
  by_cases h : 0 ≤ n
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact (regularComplexModuleSupport_homology U m).isZero_iff.mpr
      (relativeSupportSheaf_isZero_of_normalCharts i U hU N m (by exact_mod_cast hn))
  · let W := regularComplexModuleSupport U
    let : W.obj.IsStrictlyGE 0 := inferInstanceAs (CochainComplex.IsStrictlyGE ((S U).extend E) 0)
    apply ((DerivedCategory.homologyFunctorFactors (A X) n).app W.obj).isZero_iff.mpr
    exact (HomologicalComplex.ExactAt.of_isZero
      (CochainComplex.isZero_of_isStrictlyGE W.obj 0 n (by omega))).isZero_homology

include hU N in
theorem regularComplexModuleSupport_pure :
    ((Q X).obj (regularComplexModuleSupport U)).IsLE 2 ∧
      ((Q X).obj (regularComplexModuleSupport U)).IsGE 2 := by
  let A₀ := (Q X).obj (regularComplexModuleSupport U)
  refine ⟨(A₀.isLE_ι_obj_iff 2).mp ((DerivedCategory.isLE_iff _ _).mpr ?_),
    (A₀.isGE_ι_obj_iff 2).mp ((DerivedCategory.isGE_iff _ _).mpr ?_)⟩
  · intro n hn
    exact regularComplexModuleSupport_homology_isZero i U hU N n (by omega)
  · intro n hn
    exact regularComplexModuleSupport_homology_isZero i U hU N n (by omega)

variable (hi : Topology.IsClosedEmbedding i) (θ : (P U).obj (op ⊤))
  (hθ : ∀ y : D, (P U).germ ⊤ (i y) (by trivial) θ ≠ 0)

/-- The oriented constant sheaf on the divisor, in degree two, identifies
with the actual complex-vector-space supported cochains. -/
def regularComplexModuleSupportOrientation :
    (F X).obj (L i) ≅ (Q X).obj (regularComplexModuleSupport U) := by
  let A₀ := (Q X).obj (regularComplexModuleSupport U)
  let hp := regularComplexModuleSupport_pure i U hU N
  let : A₀.IsLE 2 := hp.1
  let : A₀.IsGE 2 := hp.2
  let e := regularComplexOrientationLineIso_of_normalCharts i hi U hU θ N hθ ≪≫
    (regularComplexModuleSupport_homology U 2).symm
  exact (F X).mapIso e ≪≫ (singleDegreeIso A₀ 2).symm

theorem regularComplexModuleSupportOrientation_homology :
    (singleCohomologyIso (A X) 2).inv.app (L i) ≫
      (H X 2).map (regularComplexModuleSupportOrientation i U hU N hi θ hθ).hom ≫
      (regularComplexModuleSupport_homology U 2).hom =
    (regularComplexOrientationLineIso_of_normalCharts i hi U hU θ N hθ).hom := by
  let A₀ := (Q X).obj (regularComplexModuleSupport U)
  let hp := regularComplexModuleSupport_pure i U hU N
  let : A₀.IsLE 2 := hp.1
  let : A₀.IsGE 2 := hp.2
  let e := regularComplexOrientationLineIso_of_normalCharts i hi U hU θ N hθ ≪≫
    (regularComplexModuleSupport_homology U 2).symm
  let a := singleDegreeIso A₀ 2
  let b := singleCohomologyIso (A X) 2
  let c := (H X 2).mapIso a
  have ha : c.hom ≫ b.hom.app ((H X 2).obj A₀) = 𝟙 _ := singleDegreeIso_homology_normalized A₀ 2
  have ha' : (b.inv.app ((H X 2).obj A₀)) ≫ c.inv = 𝟙 _ := by
    let E₀ := b.app ((H X 2).obj A₀)
    change E₀.inv ≫ c.inv = 𝟙 _
    apply (cancel_mono (c.hom ≫ E₀.hom)).mp
    rw [Category.assoc,c.inv_hom_id_assoc,E₀.inv_hom_id,Category.id_comp]
    exact ha.symm
  have hb : b.inv.app (L i) ≫ (H X 2).map ((F X).map e.hom) =
      e.hom ≫ b.inv.app ((H X 2).obj A₀) := (b.inv.naturality e.hom).symm
  change b.inv.app (L i) ≫ (H X 2).map (((F X).mapIso e).hom ≫ a.inv) ≫
    (regularComplexModuleSupport_homology U 2).hom = _
  rw [(H X 2).map_comp, Functor.mapIso_hom, Category.assoc, reassoc_of% hb]
  change e.hom ≫ b.inv.app ((H X 2).obj A₀) ≫ c.inv ≫ (regularComplexModuleSupport_homology U 2).hom = _
  rw [reassoc_of% ha']
  simp only [e,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id]

#print axioms regularComplexModuleSupport_pure
#print axioms regularComplexModuleSupportOrientation_homology

end
end MumfordUpstream.ComplexRegularSupportLine
