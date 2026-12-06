import MumfordUpstream.AdditiveHolomorphicConstantCochain
import MumfordUpstream.ComplexDerivedConstantScalar

/-! The ordinary holomorphic augmentation preserves the actual
multiplication on the underlying additive complex constants. -/

namespace MumfordUpstream.NativeHolomorphicSheafPullback

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.ComplexCochainScalar MumfordUpstream.ComplexSupportInjective
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev B := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev F : C ⥤ B := forget₂ _ _
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev S (X : TopCat.{0}) := X.Sheaf C
private abbrev Z (X : TopCat.{0}) := DeRhamResolution.constantComplexSheafOn X
private abbrev G (X : TopCat.{0}) := sheafForget X
private abbrev Cst (X : TopCat.{0}) := constantSheaf (J X) B
private abbrev Cp (X : TopCat.{0}) : B ⥤ (Opens X)ᵒᵖ ⥤ B := Functor.const (Opens X)ᵒᵖ
local instance (X : TopCat.{0}) : (G X).PreservesZeroMorphisms := ⟨by intros; rfl⟩
private abbrev Gn (X : TopCat.{0}) := (G X).mapHomologicalComplex (.up ℕ)

private theorem additiveStandardComplexConstantIso_scalar (X : TopCat.{0}) (s : ℂ) :
    complexConstantSheafScalar X s ≫ (additiveStandardComplexConstantIso X).hom =
      (additiveStandardComplexConstantIso X).hom ≫ (G X).map (complexSheafScalar X (Z X) s) := by
  let M := ModuleCat.of ℂ ℂ
  let ν := F.map (s • 𝟙 M)
  let u := toSheafify (J X) ((Cp X).obj (AddCommGrpCat.of ℂ))
  let v := toSheafify (J X) (constantComplexPresheaf X)
  let h := (additiveStandardComplexConstantIso X).hom
  let a := (G X).map (complexSheafScalar X (Z X) s)
  let m := (Cst X).map ν
  have ha : u ≫ m.hom = (Cp X).map ν ≫ u := (toSheafify_naturality (J X) ((Cp X).map ν)).symm
  have hv : (Cp X).map ν ≫ Functor.whiskerRight v F = Functor.whiskerRight v F ≫ a.hom := by
    apply NatTrans.ext
    funext W
    change F.map (s • 𝟙 M) ≫ F.map (v.app W) =
      F.map (v.app W) ≫ F.map (s • 𝟙 _)
    rw [← F.map_comp,← F.map_comp]
    exact congrArg F.map (moduleScalar_comm (v.app W) s).symm
  apply CategoryTheory.Sheaf.hom_ext
  apply sheafify_hom_ext
  · exact ((G X).obj (Z X)).property
  change u ≫ m.hom ≫ h.hom = u ≫ h.hom ≫ a.hom
  have he : u ≫ h.hom = Functor.whiskerRight v F := additiveStandardComplexConstantIso_unit X
  calc
    _ = ((Cp X).map ν ≫ u) ≫ h.hom := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h.hom) ha)
    _ = (Cp X).map ν ≫ Functor.whiskerRight v F := (Category.assoc _ _ _).trans (congrArg ((Cp X).map ν ≫ ·) he)
    _ = Functor.whiskerRight v F ≫ a.hom := hv
    _ = _ := (congrArg (· ≫ a.hom) he.symm).trans (Category.assoc _ _ _)

theorem additiveStandardComplexConstantIso_comp_scalar (X : TopCat.{0}) (s : ℂ) :
    complexConstantSheafScalar X s ≫ (additiveStandardComplexConstantIso X).hom =
      (additiveStandardComplexConstantIso X).hom ≫ (G X).map (complexSheafScalar X (Z X) s) :=
  additiveStandardComplexConstantIso_scalar X s

#print axioms additiveStandardComplexConstantIso_comp_scalar

private theorem complexSheafComplexScalar_natural {X : TopCat.{0}}
    {K L : CochainComplex (S X) ℕ} (f : K ⟶ L) (s : ℂ) :
    complexSheafComplexScalar X K s ≫ f = f ≫ complexSheafComplexScalar X L s := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact (complexSheafScalar_naturality (f.f n) s).symm

private theorem complexSheafComplexScalar_single₀ (X : TopCat.{0}) (L : S X) (s : ℂ) :
    complexSheafComplexScalar X ((CochainComplex.single₀ (S X)).obj L) s =
      (CochainComplex.single₀ (S X)).map (complexSheafScalar X L s) := by
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : n = 0
  · subst n
    simp only [CochainComplex.single₀_map_f_zero]
    rfl
  · exact (isZero_single_obj_X (.up ℕ) 0 L n hn).eq_of_src _ _

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

private abbrev X := TopCat.of M
private abbrev H := Holomorphic.SheafComplex.sheafComplex E M

/-- Scalar multiplication on the actual additive holomorphic cochains. -/
def additiveHolomorphicCochainScalar (s : ℂ) :
    (Gn (X (M := M))).obj (H (E := E) (M := M)) ⟶ (Gn (X (M := M))).obj (H (E := E) (M := M)) :=
  (Gn (X (M := M))).map (complexSheafComplexScalar (X (M := M)) (H (E := E) (M := M)) s)

theorem additiveHolomorphicConstantAugmentation_scalar (s : ℂ) :
    complexStandardConstantScalar (X (M := M)) s ≫ additiveHolomorphicConstantAugmentation (E := E) (M := M) =
      additiveHolomorphicConstantAugmentation (E := E) (M := M) ≫ additiveHolomorphicCochainScalar (E := E) (M := M) s := by
  let T := X (M := M)
  let : (G T).PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let U := (CochainComplex.single₀ (A T))
  let V := (CochainComplex.single₀ (S T))
  let q := Gn T
  let h := additiveHolomorphicConstantCochainIso T
  let b := holomorphicConstantAugmentation E M
  let a := complexSheafScalar T (Z T) s
  let v := (singleMapHomologicalComplex (G T) (.up ℕ) 0).inv.app (Z T)
  have ha : additiveHolomorphicConstantAugmentation (E := E) (M := M) = h.hom ≫ q.map b :=
    additiveHolomorphicConstantAugmentation_factor
  have h₁ : complexStandardConstantScalar T s ≫ h.hom = h.hom ≫ q.map (V.map a) := by
    let e := (additiveStandardComplexConstantIso T).hom
    have h₀ := additiveStandardComplexConstantIso_scalar T s
    have hn : U.map ((G T).map a) ≫ v = v ≫ q.map (V.map a) :=
      (singleMapHomologicalComplex (G T) (.up ℕ) 0).inv.naturality a
    change U.map (complexConstantSheafScalar T s) ≫ (U.map e ≫ v) =
      (U.map e ≫ v) ≫ q.map (V.map a)
    rw [← Category.assoc,← U.map_comp,h₀,U.map_comp,Category.assoc,hn,Category.assoc]
  have h₂ : V.map a ≫ b = b ≫ complexSheafComplexScalar T (H (E := E) (M := M)) s := by
    rw [← complexSheafComplexScalar_single₀]
    exact complexSheafComplexScalar_natural b s
  change complexStandardConstantScalar T s ≫ additiveHolomorphicConstantAugmentation (E := E) (M := M) =
    additiveHolomorphicConstantAugmentation (E := E) (M := M) ≫ q.map (complexSheafComplexScalar T _ s)
  rw [ha,← Category.assoc,h₁,Category.assoc,← q.map_comp,h₂,q.map_comp,Category.assoc]

#print axioms additiveHolomorphicConstantAugmentation_scalar

end
end MumfordUpstream.NativeHolomorphicSheafPullback
