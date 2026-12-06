import MumfordUpstream.HolomorphicConstantAugmentation
import MumfordUpstream.ComplexSingularAugmentationOpen

/-! Coefficient restriction in the actual additive holomorphic sheaf is
the usual constant-sheaf restriction. -/

namespace MumfordUpstream.NativeHolomorphicSheafPullback

open CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.ComplexSingularSupportDerived
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev F : C ⥤ Ab := forget₂ _ _
private abbrev cs (X : TopCat.{0}) := (constantSheaf (Opens.grothendieckTopology X) Ab).obj (AddCommGrpCat.of ℂ)
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev u (X : TopCat.{0}) :=
  toSheafify (J X) ((Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of ℂ))
private abbrev U (X : TopCat.{0}) := toSheafify (J X) (constantComplexPresheaf X)

/-- The actual underlying standard complex constant sheaf, identified
with standard constants in the additive category. -/
def additiveStandardComplexConstantIso (X : TopCat.{0}) :
    cs X ≅ (sheafForget X).obj (DeRhamResolution.constantComplexSheafOn X) :=
  complexSingularConstantIso X ≪≫ ((sheafForget X).mapIso
    (DeRhamResolution.constantComplexLocallyConstantIsoOn X)).symm

theorem additiveStandardComplexConstantIso_unit (X : TopCat.{0}) :
    u X ≫ (additiveStandardComplexConstantIso X).hom.hom = Functor.whiskerRight (U X) F := by
  let i := (sheafForget X).map (DeRhamResolution.constantComplexLocallyConstantIsoOn X).hom
  let k := (complexSingularConstantIso X).hom.hom
  let I := (TopCat.Sheaf.forget Ab X).map i
  let e := additiveStandardComplexConstantIso X
  let u₀ := (complexSingularConstantIso X).hom
  let u₁ := (sheafForget X).mapIso (DeRhamResolution.constantComplexLocallyConstantIsoOn X)
  have hh : e.hom ≫ i = u₀ := by
    change (u₀ ≫ u₁.inv) ≫ u₁.hom = u₀
    exact (Category.assoc _ _ _).trans ((congrArg (u₀ ≫ ·) u₁.inv_hom_id).trans (Category.comp_id _))
  have h : e.hom.hom ≫ I = k := by
    exact ((TopCat.Sheaf.forget Ab X).map_comp e.hom i).symm.trans
      (congrArg (TopCat.Sheaf.forget Ab X).map hh)
  have h' : Functor.whiskerRight (U X) F ≫ I = Functor.whiskerRight (constantToLocallyConstant X) F := by
    change Functor.whiskerRight (U X) F ≫
      Functor.whiskerRight (DeRhamResolution.constantComplexLocallyConstantIsoOn X).hom.hom F = _
    rw [← Functor.whiskerRight_comp]
    exact congrArg (fun m => Functor.whiskerRight m F) (constantSheafLocallyConstantIso_fac X)
  let : IsIso I := by dsimp only [I,i]; infer_instance
  apply (cancel_mono I).mp
  exact ((Category.assoc _ _ _).trans (congrArg (u X ≫ ·) h)).trans
    ((complexSingularConstantIso_unit X).trans h'.symm)

variable {E F₀ M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [NormedSpace ℂ F₀] [IsScalarTower ℝ ℂ F₀]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F₀ N] [IsManifold 𝓘(ℂ,F₀) ∞ N]

def additiveHolomorphicConstantToZeroSheaf :
    cs (TopCat.of M) ⟶ (sheafForget (TopCat.of M)).obj ((SheafComplex.sheafComplex E M).X 0) :=
  (additiveStandardComplexConstantIso (TopCat.of M)).hom ≫
    (sheafForget (TopCat.of M)).map (holomorphicConstantToZeroSheaf E M)

theorem additiveHolomorphicConstantToZeroSheaf_unit :
    u (TopCat.of M) ≫ (additiveHolomorphicConstantToZeroSheaf (E := E) (M := M)).hom =
      Functor.whiskerRight (constantToHolomorphicZeroPresheaf (E := E) (M := M)) F := by
  let T := TopCat.of M
  let e := (additiveStandardComplexConstantIso T).hom.hom
  let r := (holomorphicConstantToZeroSheaf E M).hom
  change u T ≫ e ≫ Functor.whiskerRight r F = _
  rw [← Category.assoc,additiveStandardComplexConstantIso_unit,← Functor.whiskerRight_comp]
  exact congrArg (fun m => Functor.whiskerRight m F) (holomorphicConstantToZeroSheaf_unit E M)

variable (f : M → N) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F₀) ∞ f)

private abbrev g := holomorphicTopHom f hf
private abbrev P := TopCat.Sheaf.pushforward Ab (g f hf)
private abbrev b := (sheafForget (TopCat.of N)).map ((holomorphicSheafDirectPullback f hf).f 0)

theorem additiveHolomorphicConstantToZeroSheaf_pullback :
    additiveHolomorphicConstantToZeroSheaf (E := F₀) (M := N) ≫ b f hf =
      constantRestriction (g f hf) (AddCommGrpCat.of ℂ) ≫
        (P f hf).map (additiveHolomorphicConstantToZeroSheaf (E := E) (M := M)) := by
  let X := TopCat.of M
  let Y := TopCat.of N
  let a₀ := (additiveHolomorphicConstantToZeroSheaf (E := F₀) (M := N)).hom
  let a₁ := (additiveHolomorphicConstantToZeroSheaf (E := E) (M := M)).hom
  let k₀ := Functor.whiskerRight (constantToHolomorphicZeroPresheaf (E := F₀) (M := N)) F
  let k₁ := Functor.whiskerRight (constantToHolomorphicZeroPresheaf (E := E) (M := M)) F
  let A := TopCat.Presheaf.pushforward Ab (g f hf)
  let p := (b f hf).hom
  let r := (constantRestriction (g f hf) (AddCommGrpCat.of ℂ)).hom
  have h₀ : k₀ ≫ p = A.map k₁ := by
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro z
    let Z := (Opens.map (g f hf)).obj V.unop
    have h := holomorphicSheafDirectPullback_app f hf V.unop 0
      (holomorphicConstantForm (E := F₀) (M := V.unop) z)
    refine h.trans ?_
    apply congrArg (fun t => (SheafSections.holomorphicSheafSectionIso E M Z 0).hom t)
    exact holomorphicConstantForm_pullback _ _ z
  have h₁ : u Y ≫ a₀ = k₀ := additiveHolomorphicConstantToZeroSheaf_unit
  have h₂ : u X ≫ a₁ = k₁ := additiveHolomorphicConstantToZeroSheaf_unit
  have h₃ : u Y ≫ r = A.map (u X) :=
    toSheafify_constantRestriction (g f hf) (AddCommGrpCat.of ℂ)
  apply Sheaf.hom_ext
  apply sheafify_hom_ext
  · exact ((P f hf).obj ((sheafForget X).obj ((SheafComplex.sheafComplex E M).X 0))).property
  change u Y ≫ (a₀ ≫ p) = u Y ≫ (r ≫ A.map a₁)
  calc
    _ = (u Y ≫ a₀) ≫ p := (Category.assoc _ _ _).symm
    _ = k₀ ≫ p := congrArg (· ≫ p) h₁
    _ = A.map k₁ := h₀
    _ = A.map (u X ≫ a₁) := congrArg A.map h₂.symm
    _ = _ := (A.map_comp _ _).trans ((congrArg (· ≫ A.map a₁) h₃.symm).trans (Category.assoc _ _ _))

#print axioms additiveHolomorphicConstantToZeroSheaf_pullback

end
end MumfordUpstream.NativeHolomorphicSheafPullback
