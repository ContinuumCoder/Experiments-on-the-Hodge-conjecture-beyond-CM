import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.RestrictedSectionBases
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.ModuleSectionIdentity
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Finiteness.Descent

/-! Global sections on a restricted modification are the actual
sections of its direct image on the affine base open. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Coefficient.GlobalSectionsFunctor Global.ModuleSectionIdentity Open.RestrictedSectionBases

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {X S : Scheme.{0}} (f : X ⟶ S) (V : S.Opens) (M : X.Modules)

private abbrev W := f ⁻¹ᵁ V
private abbrev P := (Scheme.Modules.pushforward f).obj M
private abbrev R := Γ(V.toScheme, ⊤)
private abbrev A := Γ(S,V)
private abbrev K := (coefficientGlobalSectionsFunctor (f ∣_ V).appTop.hom).obj (M.restrict (W f V).ι)
private abbrev J := ModuleCat.of (A V) Γ(P f M,V)

private theorem restrictedTopRingMap :
    (f ∣_ V).appTop ≫ (W f V).topIso.hom = V.topIso.hom ≫ f.app V := by
  rw [← f.resLE_eq_morphismRestrict,Scheme.Hom.appTop,Scheme.Hom.resLE_app_top,
    Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,Scheme.Hom.appLE_eq_app]

def pushforwardAffineOpenSectionsEquiv :
    K f V M ≃ₗ[R V] (ModuleCat.restrictScalars V.topIso.hom.hom).obj (J f V M) := by
  let W₀ := W f V
  let e := moduleRestrictTopIso M W₀
  let e₀ := coefficientGlobalSectionsNativeIso (f ∣_ V).appTop.hom (M.restrict W₀.ι)
  refine e₀.trans { __ := e.addCommGroupIsoToAddEquiv, map_smul' := ?_ }
  intro r x
  let x₀ : Γ(M.restrict W₀.ι,⊤) := x
  change e.hom ((f ∣_ V).appTop r • x₀) = f.app V (V.topIso.hom r) • e.hom x₀
  exact (moduleRestrictTopIso_smul M W₀ ((f ∣_ V).appTop r) x₀).trans
    (congrArg (fun z : Γ(X,W₀) => z • e.hom x₀) (ConcreteCategory.congr_hom (restrictedTopRingMap f V) r))

theorem pushforwardAffineOpenSections_flat_finite
    (hFlat : Module.Flat (R V) (K f V M)) (hFinite : Module.Finite (R V) (K f V M)) :
    Module.Flat (A V) Γ(P f M,V) ∧ Module.Finite (A V) Γ(P f M,V) := by
  let e := pushforwardAffineOpenSectionsEquiv f V M
  let : Module.Flat (R V) (K f V M) := hFlat
  let : Module.Finite (R V) (K f V M) := hFinite
  let G := (ModuleCat.restrictScalars V.topIso.hom.hom).obj (J f V M)
  let : Module.Flat (R V) G := Module.Flat.of_linearEquiv e.symm
  let : Module.Finite (R V) G := Module.Finite.equiv e
  let : Algebra (A V) (R V) := V.topIso.inv.hom.toAlgebra
  let : IsScalarTower (A V) (R V) G := IsScalarTower.of_algebraMap_smul (fun r x => by
    change V.topIso.hom (V.topIso.inv r) • x = r • x
    rw [Iso.inv_hom_id_apply])
  let : Module.Flat (A V) (R V) := RingHom.flat_algebraMap_iff.mp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso V.topIso.inv))
  let : Module.Finite (A V) (R V) := RingHom.Finite.of_surjective V.topIso.inv.hom
    (ConcreteCategory.bijective_of_isIso V.topIso.inv).surjective
  exact ⟨Module.Flat.trans (A V) (R V) G,Module.Finite.trans (R V) G⟩

#print axioms pushforwardAffineOpenSections_flat_finite

end
end MumfordUpstream
