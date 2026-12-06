import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.OpenIsomorphismGluing
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.NestedOpenModuleFrames
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenModule.MapValueFunctoriality

/-! # Checking compatibility of local module isomorphisms on generators -/

namespace MumfordUpstream.CubicProjectiveCechAgreement

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

def freePullbackIso {X Y : Scheme.{0}} (f : X ⟶ Y) (I : Type) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.free (R := Y.ringCatSheaf) I) ≅
      SheafOfModules.free (R := X.ringCatSheaf) I := by
  let F := Scheme.Modules.pullback f
  let U : I → Y.Modules := fun _ => Line.Bundles.structureModule Y
  let V : I → X.Modules := fun _ => Line.Bundles.structureModule X
  exact (asIso (sigmaComparison F U)).symm ≪≫
    Sigma.mapIso (f := F.obj ∘ U) (g := V) (fun _ => Line.Bundles.structureModulePullbackIso f)

def restrictedFreeFrame {X : Scheme.{0}} {U W : X.Opens} {M : X.Modules} {I : Type}
    (h : W ≤ U) (e : M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) I) :
    M.restrict W.ι ≅ SheafOfModules.free (R := W.toScheme.ringCatSheaf) I := by
  let f := X.homOfLE h
  let V := SheafOfModules.free (R := U.toScheme.ringCatSheaf) I
  exact NestedOpenModuleFrames.nestedRestrictionIso h M ≪≫
    (Scheme.Modules.restrictFunctor f).mapIso e ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback f).app V ≪≫ freePullbackIso f I

def restrictLocalMap {X : Scheme.{0}} {M N : X.Modules} {U W : X.Opens} (h : W ≤ U)
    (f : M.restrict U.ι ⟶ N.restrict U.ι) : M.restrict W.ι ⟶ N.restrict W.ι :=
  OpenModule.MapValueFunctoriality.restrictOpenModuleMapTo (X.homOfLE h) U.ι W.ι (X.homOfLE_ι h) f

theorem restrictLocalMap_value {X : Scheme.{0}} {M N : X.Modules} {U W V : X.Opens}
    (h : W ≤ U) (hV : V ≤ W) (f : M.restrict U.ι ⟶ N.restrict U.ι) :
    Module.OpenMapGluing.moduleMapOnOpen W (restrictLocalMap h f) V hV =
      Module.OpenMapGluing.moduleMapOnOpen U f V (hV.trans h) := by
  apply LinearMap.ext
  intro s
  exact OpenModule.MapValueFunctoriality.restrictOpenModuleMapTo_value
    (X.homOfLE h) U.ι W.ι (X.homOfLE_ι h) f V
      (by rwa [W.opensRange_ι]) (by rw [U.opensRange_ι]; exact hV.trans h) s

def OverlapSectionsAgreement {X : Scheme.{0}} {M N : X.Modules} {ι : Type}
    (U : ι → X.Opens)
    (J : ι → Type)
    (frame : ∀ i, M.restrict (U i).ι ≅ SheafOfModules.free (R := (U i).toScheme.ringCatSheaf) (J i))
    (e : ∀ i, M.restrict (U i).ι ≅ N.restrict (U i).ι) : Prop :=
    ∀ i j (k : J i),
      let W := U i ⊓ U j
      let G := restrictedFreeFrame (W := W) inf_le_left (frame i)
      let a := restrictLocalMap (W := W) inf_le_left (e i).hom
      let b := restrictLocalMap (W := W) inf_le_right (e j).hom
      (N.restrict W.ι).freeHomEquiv (G.inv ≫ a) k = (N.restrict W.ι).freeHomEquiv (G.inv ≫ b) k

/-- For an open cover with a free source on each open, agreement of the
two images of each free generator on each pairwise overlap suffices to
glue the local module isomorphisms. -/
def glueIsosOfOverlapSections {X : Scheme.{0}} {M N : X.Modules} {ι : Type}
    (U : ι → X.Opens) (hU : ∀ x : X, ∃ i, x ∈ U i)
    (J : ι → Type)
    (frame : ∀ i, M.restrict (U i).ι ≅ SheafOfModules.free (R := (U i).toScheme.ringCatSheaf) (J i))
    (e : ∀ i, M.restrict (U i).ι ≅ N.restrict (U i).ι)
    (h : OverlapSectionsAgreement U J frame e) :
    M ≅ N := by
  let D : Module.OpenMapGluing.OpenCoverModuleMaps U M N :=
    { localMap := fun i => (e i).hom
      agree := by
        intro i j V hi hj
        let W := U i ⊓ U j
        let G := restrictedFreeFrame (W := W) inf_le_left (frame i)
        let a := restrictLocalMap (W := W) inf_le_left (e i).hom
        let b := restrictLocalMap (W := W) inf_le_right (e j).hom
        have he : a = b := by
          have hs : G.inv ≫ a = G.inv ≫ b :=
            (N.restrict W.ι).freeHomEquiv.injective (funext (h i j))
          calc
            a = G.hom ≫ (G.inv ≫ a) :=
              ((Category.assoc G.hom G.inv a).symm.trans
                ((congrArg (fun t => t ≫ a) G.hom_inv_id).trans (Category.id_comp a))).symm
            _ = G.hom ≫ (G.inv ≫ b) := congrArg (G.hom ≫ ·) hs
            _ = b := (Category.assoc G.hom G.inv b).symm.trans
              ((congrArg (fun t => t ≫ b) G.hom_inv_id).trans (Category.id_comp b))
        have hV : V ≤ W := le_inf hi hj
        rw [← restrictLocalMap_value (W := W) inf_le_left hV (e i).hom,
          ← restrictLocalMap_value (W := W) inf_le_right hV (e j).hom]
        exact congrArg (fun f => Module.OpenMapGluing.moduleMapOnOpen W f V hV) he }
  exact D.glueIso hU (fun i => (e i).isIso_hom)

#print axioms restrictLocalMap_value
#print axioms glueIsosOfOverlapSections

end

end MumfordUpstream.CubicProjectiveCechAgreement
