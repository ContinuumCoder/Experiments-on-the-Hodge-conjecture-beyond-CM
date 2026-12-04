import MumfordUpstream.CubicProjectiveExteriorSections

/-! A basis of the cotangent line of an affine chart trivializes its
actual sheaf of one-forms, with the specified basis vector as section. -/

namespace MumfordUpstream.AffineExteriorLineBasis

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Module
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Foundations.Scheme
open MumfordUpstream.CubicProjectiveExteriorSections
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem exists_affineExteriorLineIso
    (X : Over ProjectiveSpace.complexBase) [IsAffine X.left]
    (b : Basis (Fin 1) (Affine.ExteriorRestrictions.globalCoordinateAlgebra X)
      Ω[Affine.ExteriorRestrictions.globalCoordinateAlgebra X⁄ℂ]) :
    let A := Affine.ExteriorRestrictions.globalCoordinateAlgebra X
    let M := Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 1
    ∃ e : SheafOfModules.unit X.left.ringCatSheaf ≅ M,
      e.hom.val.app (op ⊤) (1 : Γ(X.left, ⊤)) =
        nativeExteriorSection X 1 ⊤ (exteriorPower.ιMulti A 1 fun _ => b 0) := by
  dsimp only
  let A := Affine.ExteriorRestrictions.globalCoordinateAlgebra X
  let M := Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 1
  let I := Set.powersetCard (Fin 1) 1
  let j : I := ⟨Finset.univ,by
    change (Finset.univ : Finset (Fin 1)).card = 1
    simp⟩
  let : Unique I :=
    ⟨⟨j⟩,fun s => Subtype.ext (Finset.eq_univ_of_card s.val
      (by simpa only [Fintype.card_fin] using (show s.val.card = 1 from s.property)))⟩
  let f : SheafOfModules.free (R := X.left.ringCatSheaf) I ≅ M :=
    Affine.ExteriorQuasicoherent.affineExteriorFreeIso X b 1
  let u : SheafOfModules.free (R := X.left.ringCatSheaf) I ≅ SheafOfModules.unit X.left.ringCatSheaf :=
    coproductUniqueIso _
  refine ⟨u.symm ≪≫ f,?_⟩
  have hFree : u.inv = SheafOfModules.ιFree (R := X.left.ringCatSheaf) j :=
    coproductUniqueIso_inv _
  change (u.inv ≫ f.hom).val.app (op ⊤) (1 : Γ(X.left, ⊤)) = _
  rw [hFree,← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
  rw [← SheafOfModules.unitHomEquiv_apply_coe M,Equiv.apply_symm_apply]
  have hGen := affineExteriorFreeIso_generator X b 1 j (⊤ : X.left.Opens)
  have hId : (Exterior.ModuleSheaf.exteriorFormsModulePresheaf X 1).map
      (homOfLE (le_top : (⊤ : X.left.Opens) ≤ ⊤)).op
        (Affine.ExteriorBases.globalExteriorGenerators X b 1 j) =
          Affine.ExteriorBases.globalExteriorGenerators X b 1 j := by
    exact ConcreteCategory.congr_hom
      ((Exterior.ModuleSheaf.exteriorFormsModulePresheaf X 1).presheaf.map_id (op ⊤)) _
  rw [hGen,hId]
  apply congrArg (nativeExteriorSection X 1 ⊤)
  change b.exteriorPower 1 j = _
  rw [exteriorPower.basis_apply]
  apply congrArg (exteriorPower.ιMulti A 1)
  funext i
  change b ((Set.powersetCard.ofFinEmbEquiv.symm j) i) = b 0
  exact congrArg b (Subsingleton.elim _ _)

#print axioms exists_affineExteriorLineIso

end

end MumfordUpstream.AffineExteriorLineBasis
