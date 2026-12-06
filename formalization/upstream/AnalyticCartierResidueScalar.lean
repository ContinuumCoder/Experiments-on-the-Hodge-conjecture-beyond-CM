import MumfordUpstream.AnalyticCartierLogScalar
import MumfordUpstream.AnalyticCartierOrdinaryInclusion
import MumfordUpstream.AnalyticClosedStructureChange

/-! Scalar multiplication on the ordinary, logarithmic, and closed
terms of the analytic residue sequence. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.NativeHolomorphicExteriorPullback MumfordUpstream.NativeHolomorphicSheafPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

private abbrev G (Y : Over complexBase) [IsIntegral Y.left] [Smooth Y.hom] :=
  SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)
private abbrev N (Y : Over complexBase) [IsIntegral Y.left] [Smooth Y.hom] (q : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf Y q
private abbrev E (Y : Over complexBase) [IsIntegral Y.left] [Smooth Y.hom] :=
  RegularSmoothness.NativeModel Y
private abbrev a (Y : Over complexBase) [IsIntegral Y.left] [Smooth Y.hom] (s : ℂ) :=
  additiveHolomorphicCochainScalar (E := E Y) (M := schemeComplexPoints Y) s
private abbrev e (Y : Over complexBase) [IsIntegral Y.left] [Smooth Y.hom] (q : ℕ) :=
  ModuleForget.holomorphicModuleSheafForgetIso (E Y) (schemeComplexPoints Y) q
private abbrev B := AddCommGrpCat.{0}
private abbrev P {D Y : Over complexBase} (i : D ⟶ Y) :=
  TopCat.Sheaf.pushforward B (schemeComplexPointsFunctor.map i)
local instance residueScalarPushZero {D Y : Over complexBase} (i : D ⟶ Y) :
    (P i).PreservesZeroMorphisms := ⟨by intros; rfl⟩

def analyticClosedOrdinaryScalar {D Y : Over complexBase} [IsIntegral D.left] [Smooth D.hom]
    (i : D ⟶ Y) (s : ℂ) : analyticClosedOrdinaryComplex i ⟶ analyticClosedOrdinaryComplex i :=
  ((P i).mapHomologicalComplex (.up ℕ)).map (a D s)

local instance residueScalarOverIntegral {X : Scheme.{0}} [IsIntegral X] (u : X ⟶ complexBase) :
    IsIntegral (Over.mk u).left := inferInstanceAs (IsIntegral X)
local instance residueScalarOverSmooth {X : Scheme.{0}} (u : X ⟶ complexBase) [Smooth u] :
    Smooth (Over.mk u).hom := inferInstanceAs (Smooth u)

theorem analyticClosedOrdinaryStructureIso_scalar {X : Scheme.{0}} [IsIntegral X] {Y : Over complexBase}
    {u v : X ⟶ complexBase} (h : u = v) [Smooth u] [Smooth v]
    (f : Over.mk u ⟶ Y) (g : Over.mk v ⟶ Y) (hf : f.left = g.left) (s : ℂ) :
    analyticClosedOrdinaryScalar f s ≫ (analyticClosedOrdinaryStructureIso h f g hf).hom =
      (analyticClosedOrdinaryStructureIso h f g hf).hom ≫ analyticClosedOrdinaryScalar g s := by
  subst v
  have h' : f = g := Over.OverMorphism.ext hf
  subst g
  have he : (analyticClosedOrdinaryStructureIso rfl f f hf).hom = 𝟙 _ := rfl
  rw [he, Category.comp_id, Category.id_comp]

variable {D Y : Over complexBase} [IsIntegral D.left] [Smooth D.hom] [IsIntegral Y.left] [Smooth Y.hom]

theorem analyticModuleToClosedOrdinaryScalar (i : D ⟶ Y)
    {M : SheafOfModules (StructureMorphism.analyticHolomorphicStructureSheaf Y)} (q : ℕ)
    (ρ : M ⟶ (ModulePushforwardSquare.analyticHolomorphicModulePushforward i).obj (N D q))
    (s : ℂ) :
    (G Y).map (analyticModuleConstantScalar Y M s) ≫ ((G Y).map ρ ≫ (P i).map (e D q).hom) =
      ((G Y).map ρ ≫ (P i).map (e D q).hom) ≫ (analyticClosedOrdinaryScalar i s).f q := by
  let b := analyticModuleConstantScalar D (N D q) s
  let m := analyticModuleConstantScalar Y M s
  let p := ModulePushforwardSquare.analyticHolomorphicModulePushforward i
  let γ := (P i).map (e D q).hom
  have h₁ : m ≫ ρ = ρ ≫ p.map b :=
    (analyticModuleConstantScalar_naturality Y ρ s).trans
      (congrArg (ρ ≫ ·) (analyticModuleConstantScalar_pushforward i (N D q) s))
  have h₂ : (G Y).map (p.map b) ≫ γ = γ ≫ (analyticClosedOrdinaryScalar i s).f q := by
    have hh := analyticHolomorphicModuleScalar_forget D q s
    exact ((P i).map_comp ((G D).map b) (e D q).hom).symm.trans
      ((congrArg (P i).map hh).trans ((P i).map_comp _ _))
  change (G Y).map m ≫ (G Y).map ρ ≫ γ =
    ((G Y).map ρ ≫ γ) ≫ (analyticClosedOrdinaryScalar i s).f q
  rw [← Category.assoc, ← (G Y).map_comp, h₁, (G Y).map_comp, Category.assoc, h₂,
    Category.assoc]

theorem analyticCartierOrdinaryInclusionTerm_scalar {Y : Over complexBase} [IsIntegral Y.left]
    [Smooth Y.hom] {X : Scheme.{0}} (i : X ⟶ Y.left)
    (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
    (q : ℕ) (s : ℂ) :
    (a Y s).f q ≫ analyticCartierOrdinaryInclusionTerm i hI q =
      analyticCartierOrdinaryInclusionTerm i hI q ≫ analyticCartierLogScalarTerm i hI q s := by
  let F := G Y
  let γ := e Y q
  let v := analyticModuleConstantScalar Y (N Y q) s
  let ι := (Analytification.Term.analytifiedExteriorHolomorphicIso Y q).inv ≫
    (StructureMorphism.algebraicModuleHolomorphicAnalytification Y).map (regularToCartierLogModule Y i q hI)
  let b := (a Y s).f q
  have hv : F.map v ≫ γ.hom = γ.hom ≫ b := analyticHolomorphicModuleScalar_forget Y q s
  have hγ : b ≫ γ.inv = γ.inv ≫ F.map v := by
    apply (cancel_epi γ.hom).mp
    rw [← Category.assoc, ← hv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  change b ≫ γ.inv ≫ F.map ι = (γ.inv ≫ F.map ι) ≫ _
  rw [← Category.assoc, hγ, Category.assoc, ← F.map_comp]
  exact (congrArg (fun f => γ.inv ≫ F.map f) (analyticModuleConstantScalar_naturality Y ι s)).trans
    (by rw [F.map_comp, Category.assoc]; rfl)

#print axioms analyticClosedOrdinaryStructureIso_scalar
#print axioms analyticModuleToClosedOrdinaryScalar
#print axioms analyticCartierOrdinaryInclusionTerm_scalar

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
