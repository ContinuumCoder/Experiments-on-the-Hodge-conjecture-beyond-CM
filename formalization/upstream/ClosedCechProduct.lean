import MumfordUpstream.ClosedCechSheafRows
import MumfordUpstream.ClosedConstantExtension

/-! The concrete closed Čech rows are the actual products of the closed
direct images of the locally constant sheaves of the tuple intersections. -/

namespace Mumford.ClosedCechProduct

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set Opposite
open OAI.AlgebraicGeometry.Comparison.Betti.TopologicalSheafPullback
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open Mumford.ClosedCechLocalSections Mumford.ClosedCechSheafRows

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

variable {X : TopCat.{0}} {I : Type} (Z : I → Set X)

private abbrev incl {n : ℕ} (t : Fin n → I) :=
  ClosedConstantExtension.inclusion (X := X) (intersection Z t)

private abbrev preimage {n : ℕ} (t : Fin n → I) (U : Opens X) := (Opens.map (incl Z t)).obj U

/-- Each factor is the canonical direct image, with its literal restriction. -/
def factor {n : ℕ} (t : Fin n → I) : X.Sheaf (ModuleCat ℂ) :=
  (sheafDirectImage (incl Z t)).obj (locallyConstantSheaf (TopCat.of (intersection Z t)))

private def toIntersection {n : ℕ} (t : Fin n → I) (U : Opens X) :
    C(preimage Z t U, ↥((U : Set X) ∩ intersection Z t)) :=
  ⟨fun x => ⟨x.val.val,x.property,x.val.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

private def fromIntersection {n : ℕ} (t : Fin n → I) (U : Opens X) :
    C(↥((U : Set X) ∩ intersection Z t), preimage Z t U) :=
  ⟨fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

/-- The tuple projection is precisely the original coordinate on sections. -/
def projection {n : ℕ} (t : Fin n → I) : rowSheaf Z n ⟶ factor Z t where
  hom :=
    { app := fun U => ModuleCat.ofHom {
        toFun := fun f => (f t).comap (toIntersection Z t U.unop)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        apply LocallyConstant.ext
        intro y
        rfl }

def lift {n : ℕ} {F : X.Sheaf (ModuleCat ℂ)} (g : ∀ t : Fin n → I, F ⟶ factor Z t) :
    F ⟶ rowSheaf Z n where
  hom :=
    { app := fun U => ModuleCat.ofHom {
        toFun := fun f t => ((g t).hom.app U f).comap (fromIntersection Z t U.unop)
        map_add' := by intro f h; funext t; rw [map_add]; rfl
        map_smul' := by intro a f; funext t; rw [map_smul]; rfl }
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        funext t
        apply LocallyConstant.ext
        intro y
        have he := ConcreteCategory.congr_hom ((g t).hom.naturality i) f
        exact congrArg (fun s : LocallyConstant (preimage Z t V.unop) ℂ =>
          s (fromIntersection Z t V.unop y)) he }

@[reassoc, simp] theorem lift_projection {n : ℕ} {F : X.Sheaf (ModuleCat ℂ)}
    (g : ∀ t : Fin n → I, F ⟶ factor Z t) (t : Fin n → I) :
    lift Z g ≫ projection Z t = g t := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply LocallyConstant.ext
  intro y
  rfl

theorem projection_hom_ext {n : ℕ} {F : X.Sheaf (ModuleCat ℂ)} (g h : F ⟶ rowSheaf Z n)
    (he : ∀ t, g ≫ projection Z t = h ≫ projection Z t) : g = h := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  funext t
  apply LocallyConstant.ext
  intro y
  exact congrArg (fun z : LocallyConstant (preimage Z t U.unop) ℂ =>
    z (fromIntersection Z t U.unop y))
    (ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app U) (he t)) s)

def fan (n : ℕ) : Fan (factor Z (n := n)) := Fan.mk (rowSheaf Z n) (projection Z)

def fan_isLimit (n : ℕ) : IsLimit (fan Z n) := by
  refine Fan.IsLimit.mk _ (fun s => lift Z (fun t => s.π.app ⟨t⟩)) ?_ ?_
  · intro s t
    exact lift_projection Z _ t
  · intro s a ha
    apply projection_hom_ext Z
    intro t
    rw [lift_projection]
    exact ha t

/-- Canonical identification with the categorical product used for
the de Rham columns. -/
def productIso (n : ℕ) : rowSheaf Z n ≅ ∏ᶜ (factor Z (n := n)) :=
  IsLimit.conePointUniqueUpToIso (fan_isLimit Z n) (limit.isLimit _)

#print axioms fan_isLimit
#print axioms productIso

end
end Mumford.ClosedCechProduct
