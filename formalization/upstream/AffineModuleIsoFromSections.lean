import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.SectionCounit
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.RestrictedSectionBases

/-! The affine section equivalence recovers a specified comparison of
module sections, including the scalar transport over an open scheme. -/

namespace MumfordUpstream.AffineModuleIsoFromSections

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Affine.SectionAdjunction.AffineSectionAdjunction
open Open.RestrictedSectionBases

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {X : Scheme.{0}} [IsAffine X] {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]

/-- The quasi-coherent sheaf isomorphism induced by a specified
isomorphism of global sections on an affine scheme. -/
def ofSections (e : (sections X).obj M ≅ (sections X).obj N) : M ≅ N :=
  (Affine.SectionCounit.AffineSectionAdjunction.counitIso X M).symm ≪≫
    (left X).mapIso e ≪≫ Affine.SectionCounit.AffineSectionAdjunction.counitIso X N

theorem ofSections_global (e : (sections X).obj M ≅ (sections X).obj N) :
    (sections X).map (ofSections e).hom = e.hom := by
  let G := sections X
  let L := left X
  let a := adjunction X
  let c := Affine.SectionCounit.AffineSectionAdjunction.counitIso X M
  let d := Affine.SectionCounit.AffineSectionAdjunction.counitIso X N
  have hc : a.unit.app (G.obj M) ≫ G.map c.hom = 𝟙 _ := a.right_triangle_components M
  have hd : a.unit.app (G.obj N) ≫ G.map d.hom = 𝟙 _ := a.right_triangle_components N
  have hci : G.map c.inv = a.unit.app (G.obj M) := by
    apply (cancel_mono (G.map c.hom)).mp
    rw [hc, ← G.map_comp, c.inv_hom_id, G.map_id] <;> rfl
  have he : a.unit.app (G.obj M) ≫ G.map (L.map e.hom) = e.hom ≫ a.unit.app (G.obj N) :=
    (a.unit.naturality e.hom).symm
  change G.map (c.inv ≫ L.map e.hom ≫ d.hom) = e.hom
  rw [Functor.map_comp, Functor.map_comp, hci, ← Category.assoc,
    he, Category.assoc, hd]
  exact Category.comp_id e.hom

omit [N.IsQuasicoherent] in
theorem hom_ext_global {f g : M ⟶ N} (h : (sections X).map f = (sections X).map g) : f = g := by
  let L := left X
  let G := sections X
  let a := adjunction X
  let c := Affine.SectionCounit.AffineSectionAdjunction.counitIso X M
  have hf : L.map (G.map f) ≫ a.counit.app N = c.hom ≫ f := a.counit.naturality f
  have hg : L.map (G.map g) ≫ a.counit.app N = c.hom ≫ g := a.counit.naturality g
  apply (cancel_epi c.hom).mp
  rw [← hf, ← hg, h]

section Open

variable {Y : Scheme.{0}} {P Q : Y.Modules} (U : Y.Opens)

/-- A linear equivalence on the original open transports to the
global sections of the two restricted modules. -/
def restrictTopSectionEquiv (e : Γ(P,U) ≃ₗ[Γ(Y,U)] Γ(Q,U)) :
    Γ(P.restrict U.ι,⊤) ≃ₗ[Γ(U.toScheme,⊤)] Γ(Q.restrict U.ι,⊤) where
  __ := ((moduleRestrictTopIso P U).addCommGroupIsoToAddEquiv.trans e.toAddEquiv).trans
    (moduleRestrictTopIso Q U).symm.addCommGroupIsoToAddEquiv
  map_smul' r x := by
    let c := moduleRestrictTopIso P U
    let d := moduleRestrictTopIso Q U
    apply (ConcreteCategory.bijective_of_isIso d.hom).injective
    change d.hom (d.inv (e (c.hom (r • x)))) = d.hom (r • d.inv (e (c.hom x)))
    have hc : c.hom (r • x) = U.topIso.hom r • c.hom x :=
      moduleRestrictTopIso_smul P U r x
    have hd : d.hom (r • d.inv (e (c.hom x))) = U.topIso.hom r • d.hom (d.inv (e (c.hom x))) :=
      moduleRestrictTopIso_smul Q U r (d.inv (e (c.hom x)))
    have hu (z : Γ(Q,U)) : d.hom (d.inv z) = z := ConcreteCategory.congr_hom d.inv_hom_id z
    rw [hc, hd, map_smul, hu, hu]

#print axioms ofSections_global
#print axioms hom_ext_global
#print axioms restrictTopSectionEquiv

end Open
end
end MumfordUpstream.AffineModuleIsoFromSections
