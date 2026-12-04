import MumfordUpstream.CartierLogPoleFrameTransport

/-! Evaluation describes the actual sheaf-dual transition of a
regular generator, independently of the chosen local trivialization. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local instance evalSectionRingCommutative (X : Scheme.{0}) :
    ∀ U, IsMulCommutative (X.ringCatSheaf.obj.obj U) := fun U => by
  change IsMulCommutative (X.presheaf.obj U)
  exact IsMulCommutative.of_comm mul_comm

variable {X : Scheme.{0}} (M : X.Modules)

private abbrev R (U : X.Opens) := X.ringCatSheaf.obj.obj (op U)
private abbrev L (U : X.Opens) := M.over U ⟶ SheafOfModules.unit (X.ringCatSheaf.over U)
private abbrev ev (U : X.Opens) := Evaluation.SheafOfModules.evalSection X.ringCatSheaf M U

local instance evalSectionDualModule (U : X.Opens) : Module (R U) (L M U) :=
  Dual.SheafOfModules.dualSectionsModule X.ringCatSheaf M U

/-- A dual section of a line is uniquely determined by its value on
a section normalized to one under the given trivialization. -/
theorem sheafDualEvaluation_generator_injective (U : X.Opens)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (x : M.val.obj (op U)) (hx : ev M U e.hom x = 1) :
    Function.Injective (fun p : L M U => ev M U p x) := by
  intro p q h
  let R₀ := X.ringCatSheaf
  let E := Dual.SheafOfModules.dualUnitSectionsEquiv R₀ U
  have hp := InvertibleEvaluation.SheafOfModules.evalSection_factor R₀ M U e p x
  have hq := InvertibleEvaluation.SheafOfModules.evalSection_factor R₀ M U e q x
  change ev M U p x = E (e.inv ≫ p) * ev M U e.hom x at hp
  change ev M U q x = E (e.inv ≫ q) * ev M U e.hom x at hq
  have he : e.inv ≫ p = e.inv ≫ q := E.injective (by simpa only [hx, mul_one] using hp.symm.trans (h.trans hq))
  exact (cancel_epi e.inv).mp he

/-- In the actual sheaf dual, a change by a unit in the original
line induces multiplication by the inverse unit in the dual line. -/
theorem sheafDualEvaluation_of_scaled_generator (U : X.Opens)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (x : M.val.obj (op U)) (hx : ev M U e.hom x = 1)
    (u : (R U)ˣ) (p : L M U) (hp : ev M U p ((u : R U) • x) = 1) :
    p = (u⁻¹ : (R U)ˣ).val • e.hom := by
  let R₀ := X.ringCatSheaf
  apply sheafDualEvaluation_generator_injective M U e x hx
  change ev M U p x = ev M U ((u⁻¹ : (R U)ˣ).val • e.hom) x
  have h₀ : ev M U ((u⁻¹ : (R U)ˣ).val • e.hom) x =
      (u⁻¹ : (R U)ˣ).val • ev M U e.hom x :=
    Evaluation.SheafOfModules.evalSection_smul_left R₀ M U e.hom (u⁻¹ : (R U)ˣ).val x
  rw [h₀, hx, smul_eq_mul, mul_one]
  have hp' : ev M U p ((u : R U) • x) = (u : R U) • ev M U p x :=
    Evaluation.SheafOfModules.evalSection_smul_right R₀ M U p (u : R U) x
  rw [hp, smul_eq_mul] at hp'
  calc
    ev M U p x = (u⁻¹ : (R U)ˣ).val * ((u : R U) * ev M U p x) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (u⁻¹ : (R U)ˣ).val := by rw [← hp', mul_one]

/-- The actual restriction in the sheaf dual sends the normalized
source frame to the inverse of the ordinary line's transition unit. -/
theorem sheafDualRestriction_of_scaled_generator {U V : X.Opensᵒᵖ} (f : U ⟶ V)
    (e : M.over V.unop ≅ SheafOfModules.unit (X.ringCatSheaf.over V.unop))
    (x : M.val.obj U) (y : M.val.obj V) (hy : ev M V.unop e.hom y = 1)
    (u : (R V.unop)ˣ) (h : M.val.map f x = (u : R V.unop) • y)
    (p : L M U.unop) (hp : ev M U.unop p x = 1) :
    Dual.SheafOfModules.dualRestrict X.ringCatSheaf M f p =
      (u⁻¹ : (R V.unop)ˣ).val • e.hom := by
  apply sheafDualEvaluation_of_scaled_generator M V.unop e y hy u
  rw [← h]
  have hn := Evaluation.SheafOfModules.evalSection_naturality X.ringCatSheaf M f p x
  change ev M V.unop (Dual.SheafOfModules.dualRestrict X.ringCatSheaf M f p) (M.val.map f x) =
    X.ringCatSheaf.obj.map f (ev M U.unop p x) at hn
  rw [hn, hp, map_one]

#print axioms sheafDualEvaluation_generator_injective
#print axioms sheafDualEvaluation_of_scaled_generator
#print axioms sheafDualRestriction_of_scaled_generator

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
