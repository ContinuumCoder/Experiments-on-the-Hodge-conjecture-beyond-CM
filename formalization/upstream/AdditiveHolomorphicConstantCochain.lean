import MumfordUpstream.AdditiveNativeHolomorphicConstants
import MumfordUpstream.HolomorphicConstantCochain
import MumfordUpstream.TopologicalCochainPushforward

/-! Natural restriction of the additive holomorphic resolution of the
standard complex constant sheaf, on the actual cochains. -/

namespace MumfordUpstream.NativeHolomorphicSheafPullback

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.TopologicalCochainPushforward
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev C := ModuleCat.{0} ℂ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev F := sheafForget
private abbrev K₀ (X : TopCat.{0}) := (F X).mapHomologicalComplex (.up ℕ)
private abbrev cs (X : TopCat.{0}) := (constantSheaf (Opens.grothendieckTopology X) Ab).obj (AddCommGrpCat.of ℂ)
private abbrev mc (X : TopCat.{0}) := DeRhamResolution.constantComplexSheafOn X
private abbrev O (X : TopCat.{0}) := (CochainComplex.single₀ (A X)).obj (cs X)
private abbrev one (X : TopCat.{0}) := (CochainComplex.single₀ (X.Sheaf C)).obj (mc X)

local instance holoConstantForgetZero (X : TopCat.{0}) : (F X).PreservesZeroMorphisms :=
  ⟨by intros; rfl⟩

variable {E F₀ M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [NormedSpace ℂ F₀] [IsScalarTower ℝ ℂ F₀]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F₀ N] [IsManifold 𝓘(ℂ,F₀) ∞ N]

private abbrev X := TopCat.of M
private abbrev Y := TopCat.of N
private abbrev H (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] :=
  (K₀ (TopCat.of M)).obj (SheafComplex.sheafComplex E M)

/-- Forgetting the coefficient module before or after forming the
concentrated constant cochain complex gives the same augmentation. -/
def additiveHolomorphicConstantCochainIso (W : TopCat.{0}) : O W ≅ (K₀ W).obj (one W) := by
  let G := F W
  letI : G.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  exact (CochainComplex.single₀ (A W)).mapIso (additiveStandardComplexConstantIso W) ≪≫
    ((singleMapHomologicalComplex G (.up ℕ) 0).app (mc W)).symm

def additiveHolomorphicConstantAugmentation :
    O (X (M := M)) ⟶ H E M := by
  let W := TopCat.of M
  let G := F W
  letI : G.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let e₁ := (CochainComplex.single₀ (A W)).map (additiveStandardComplexConstantIso W).hom
  let e₂ := (singleMapHomologicalComplex G (.up ℕ) 0).inv.app (mc W)
  exact (e₁ ≫ e₂) ≫ (K₀ W).map (holomorphicConstantAugmentation E M)

theorem additiveHolomorphicConstantAugmentation_factor :
    additiveHolomorphicConstantAugmentation (E := E) (M := M) =
      (additiveHolomorphicConstantCochainIso (X (M := M))).hom ≫
        (K₀ (X (M := M))).map (holomorphicConstantAugmentation E M) := rfl

theorem additiveHolomorphicConstantAugmentation_f_zero :
    (additiveHolomorphicConstantAugmentation (E := E) (M := M)).f 0 =
      additiveHolomorphicConstantToZeroSheaf (E := E) (M := M) := by
  simp only [additiveHolomorphicConstantAugmentation,HomologicalComplex.comp_f,
    CochainComplex.single₀_map_f_zero,singleMapHomologicalComplex_inv_app_self,
    CochainComplex.single₀ObjXSelf,Iso.refl_hom,Iso.refl_inv,Category.id_comp,
    Functor.mapHomologicalComplex_map_f,holomorphicConstantAugmentation,CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  let e := (additiveStandardComplexConstantIso (X (M := M))).hom
  let a := (F (X (M := M))).map (holomorphicConstantToZeroSheaf E M)
  change (e ≫ (F (X (M := M))).map (𝟙 _)) ≫ a = e ≫ a
  rw [(F (X (M := M))).map_id,Category.comp_id]

variable [FiniteDimensional ℝ E] in
theorem additiveHolomorphicConstantAugmentation_quasiIso :
    QuasiIso (additiveHolomorphicConstantAugmentation (E := E) (M := M)) := by
  let g := holomorphicConstantAugmentation E M
  let W := TopCat.of M
  let G := F W
  letI : G.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  letI : G.PreservesHomology := sheafForgetPreservesHomology W
  letI : G.Additive := sheafForgetAdditive W
  letI : QuasiIso g := holomorphicConstantAugmentation_quasiIso E M
  let e₁ := (CochainComplex.single₀ (A W)).map (additiveStandardComplexConstantIso W).hom
  let e₂ := (singleMapHomologicalComplex G (.up ℕ) 0).inv.app (mc W)
  let e₃ := (G.mapHomologicalComplex (.up ℕ)).map g
  letI : QuasiIso e₃ := inferInstanceAs (QuasiIso ((G.mapHomologicalComplex (.up ℕ)).map g))
  exact quasiIso_comp (e₁ ≫ e₂) e₃

variable (f : M → N) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F₀) ∞ f)

private abbrev g := holomorphicTopHom f hf
private abbrev P := TopCat.Sheaf.pushforward Ab (g f hf)
local instance holoConstantPushZero : (P f hf).PreservesZeroMorphisms := ⟨by intros; rfl⟩

def additiveNativeHolomorphicRestriction :
    H F₀ N ⟶ ((P f hf).mapHomologicalComplex (.up ℕ)).obj (H E M) :=
  (K₀ (Y (N := N))).map (holomorphicSheafDirectPullback f hf) ≫
    (underlyingPushforwardCochain (g f hf) (SheafComplex.sheafComplex E M)).hom

theorem additiveNativeHolomorphicRestriction_f (n : ℕ) :
    (additiveNativeHolomorphicRestriction f hf).f n =
      (F (Y (N := N))).map ((holomorphicSheafDirectPullback f hf).f n) := rfl

theorem additiveHolomorphicConstantAugmentation_restrict :
    additiveHolomorphicConstantAugmentation (E := F₀) (M := N) ≫ additiveNativeHolomorphicRestriction f hf =
      complexConstantRestrictionNat (g f hf) ≫
        ((P f hf).mapHomologicalComplex (.up ℕ)).map
          (additiveHolomorphicConstantAugmentation (E := E) (M := M)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
    rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f,
      additiveNativeHolomorphicRestriction_f,additiveHolomorphicConstantAugmentation_f_zero,
      Functor.mapHomologicalComplex_map_f,additiveHolomorphicConstantAugmentation_f_zero]
    have h : (complexConstantRestrictionNat (g f hf)).f 0 =
      constantRestriction (g f hf) (AddCommGrpCat.of ℂ) := by
      simp only [complexConstantRestrictionNat, HomologicalComplex.comp_f,
        CochainComplex.single₀_map_f_zero,singleMapHomologicalComplex_inv_app_self,
        CochainComplex.single₀ObjXSelf,Iso.refl_hom,Iso.refl_inv,Category.comp_id]
      let R := complexSupportPushforward (g f hf)
      let k := constantRestriction (g f hf) (AddCommGrpCat.of ℂ)
      change k ≫ 𝟙 _ ≫ R.map (𝟙 (cs (X (M := M)))) = k
      rw [R.map_id,Category.id_comp,Category.comp_id]
    exact (additiveHolomorphicConstantToZeroSheaf_pullback f hf).trans
      (congrArg (fun m => m ≫ (P f hf).map (additiveHolomorphicConstantToZeroSheaf (E := E) (M := M))) h.symm)
  | succ n =>
    exact (isZero_single_obj_X (.up ℕ) 0 (cs (Y (N := N))) (n+1) (Nat.succ_ne_zero n)).eq_of_src _ _

#print axioms additiveHolomorphicConstantAugmentation_restrict
#print axioms additiveHolomorphicConstantAugmentation_quasiIso

end
end MumfordUpstream.NativeHolomorphicSheafPullback
