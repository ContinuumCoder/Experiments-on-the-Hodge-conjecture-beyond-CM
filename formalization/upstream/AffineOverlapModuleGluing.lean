import MumfordUpstream.AffineModuleIsoFromSections
import MumfordUpstream.OpenModuleMapTopSections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.OpenIsomorphismGluing
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenModule.MapValueFunctoriality

/-! Module isomorphisms on affine opens glue if their section
values agree on the affine pairwise intersections. -/

namespace MumfordUpstream.AffineModuleIsoFromSections

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Affine.SectionAdjunction.AffineSectionAdjunction
open Open.RestrictedSectionBases
open Module.OpenMapGluing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {X : Scheme.{0}} {M N : X.Modules}

private theorem hom_ext_affineOpenValues (W : X.Opens) [IsAffine W.toScheme]
    [(M.restrict W.ι).IsQuasicoherent] {f g : M.restrict W.ι ⟶ N.restrict W.ι}
    (h : moduleMapOnOpen W f W le_rfl = moduleMapOnOpen W g W le_rfl) : f = g := by
  apply hom_ext_global
  apply ConcreteCategory.hom_ext
  intro y
  let c := moduleRestrictTopIso M W
  let d := moduleRestrictTopIso N W
  have hy := LinearMap.congr_fun h (c.hom y)
  change OpenModule.MapValues.openModuleMapValue W.ι f W W.opensRange_ι.ge (c.hom y) =
    OpenModule.MapValues.openModuleMapValue W.ι g W W.opensRange_ι.ge (c.hom y) at hy
  rw [openModuleMapValue_top W, openModuleMapValue_top W] at hy
  have hc : c.inv (c.hom y) = y := ConcreteCategory.congr_hom c.hom_inv_id y
  change d.hom (f.app ⊤ (c.inv (c.hom y))) = d.hom (g.app ⊤ (c.inv (c.hom y))) at hy
  rw [hc] at hy
  exact (ConcreteCategory.bijective_of_isIso d.hom).injective hy

private def restrictLocalMap {U W : X.Opens} (h : W ≤ U)
    (f : M.restrict U.ι ⟶ N.restrict U.ι) : M.restrict W.ι ⟶ N.restrict W.ι :=
  OpenModule.MapValueFunctoriality.restrictOpenModuleMapTo (X.homOfLE h) U.ι W.ι (X.homOfLE_ι h) f

private theorem restrictLocalMap_value {U W V : X.Opens} (h : W ≤ U) (hV : V ≤ W)
    (f : M.restrict U.ι ⟶ N.restrict U.ι) :
    moduleMapOnOpen W (restrictLocalMap h f) V hV = moduleMapOnOpen U f V (hV.trans h) := by
  apply LinearMap.ext
  intro s
  exact OpenModule.MapValueFunctoriality.restrictOpenModuleMapTo_value
    (X.homOfLE h) U.ι W.ι (X.homOfLE_ι h) f V
    (by rwa [W.opensRange_ι]) (by rw [U.opensRange_ι]; exact hV.trans h) s

/-- Equality on the whole pairwise affine intersection suffices for
gluing the specified local isomorphisms of modules. -/
def glueIsoOfAffineOverlapValues {ι : Type} (U : ι → X.Opens)
    (hU : ∀ x : X, ∃ i, x ∈ U i)
    (hAffine : ∀ i j, IsAffineOpen (U i ⊓ U j))
    (hQ : ∀ i j, (M.restrict (U i ⊓ U j).ι).IsQuasicoherent)
    (e : ∀ i, M.restrict (U i).ι ≅ N.restrict (U i).ι)
    (h : ∀ i j,
      let W := U i ⊓ U j
      moduleMapOnOpen (U i) (e i).hom W inf_le_left =
        moduleMapOnOpen (U j) (e j).hom W inf_le_right) : M ≅ N := by
  let D : OpenCoverModuleMaps U M N :=
    { localMap := fun i => (e i).hom
      agree := by
        intro i j V hi hj
        let W := U i ⊓ U j
        let : IsAffine W.toScheme := hAffine i j
        let : (M.restrict W.ι).IsQuasicoherent := hQ i j
        let a := restrictLocalMap (W := W) inf_le_left (e i).hom
        let b := restrictLocalMap (W := W) inf_le_right (e j).hom
        have hab : a = b := hom_ext_affineOpenValues W
          ((restrictLocalMap_value (W := W) inf_le_left le_rfl (e i).hom).trans
            ((h i j).trans (restrictLocalMap_value (W := W) inf_le_right le_rfl (e j).hom).symm))
        have hV : V ≤ W := le_inf hi hj
        exact (restrictLocalMap_value (W := W) inf_le_left hV (e i).hom).symm.trans
          ((congrArg (fun m => moduleMapOnOpen W m V hV) hab).trans
            (restrictLocalMap_value (W := W) inf_le_right hV (e j).hom)) }
  exact D.glueIso hU (fun i => (e i).isIso_hom)

#print axioms glueIsoOfAffineOverlapValues

end
end MumfordUpstream.AffineModuleIsoFromSections
