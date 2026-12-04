import MumfordUpstream.CubicProjectiveExteriorSectionsIso

/-! On an affine scheme with a rank-one algebraic differential basis,
every section of the native one-form sheaf is a raw Kähler section. -/

namespace MumfordUpstream.CubicProjectiveExteriorSections

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

/-- The exact map taking a raw exterior form to an algebraic sheaf section
is surjective on the full affine chart with a rank-one differential basis. -/
theorem nativeExteriorSection_affine_rankOne_surjective (X : Over ProjectiveSpace.complexBase)
    [IsAffine X.left] (b : Module.Basis (Fin 1) (Affine.ExteriorRestrictions.globalCoordinateAlgebra X)
      Ω[Affine.ExteriorRestrictions.globalCoordinateAlgebra X⁄ℂ]) :
    Function.Surjective (nativeExteriorSection X 1 (⊤ : X.left.Opens)) :=
  (CubicProjectiveExteriorSectionsIso.affineNativeExteriorSection_bijective X b 1).surjective

/-- The same raw comparison on the actual open image of a rank-one
affine chart. -/
theorem nativeExteriorSection_openAffine_rankOne_surjective
    {X Y : Over ProjectiveSpace.complexBase} (f : X ⟶ Y)
    [IsOpenImmersion f.left] [IsAffine X.left]
    (b : Module.Basis (Fin 1) (Affine.ExteriorRestrictions.globalCoordinateAlgebra X)
      Ω[Affine.ExteriorRestrictions.globalCoordinateAlgebra X⁄ℂ]) :
    Function.Surjective (nativeExteriorSection Y 1 (f.left ''ᵁ (⊤ : X.left.Opens))) := by
  let U : X.left.Opens := ⊤
  let ex := Exterior.OpenSheaf.exteriorOpenSheafIso f 1
  let M := ex.hom.val.app (op U)
  have hM : IsIso M := by
    change IsIso ((PresheafOfModules.evaluation X.left.ringCatSheaf.obj (op U)).map
      ((SheafOfModules.forget X.left.ringCatSheaf).map ex.hom))
    infer_instance
  intro s
  obtain ⟨ω, hω⟩ := nativeExteriorSection_affine_rankOne_surjective X b (M s)
  let q := Open.ExteriorPresheaf.exteriorOpenModuleMap f 1 (op U)
  have hq : IsIso q := Open.ExteriorPresheaf.exteriorOpenModuleMap_isIso f 1 (op U)
  obtain ⟨η, hη⟩ := (ConcreteCategory.bijective_of_isIso q).surjective ω
  refine ⟨η, (ConcreteCategory.bijective_of_isIso M).injective ?_⟩
  change ex.hom.val.app (op U) (nativeExteriorSection Y 1 (f.left ''ᵁ U) η) = M s
  rw [nativeExteriorSection_openImmersion, show
    Open.ExteriorPresheaf.exteriorOpenModuleMap f 1 (op U) η = ω from hη]
  exact hω

#print axioms nativeExteriorSection_affine_rankOne_surjective
#print axioms nativeExteriorSection_openAffine_rankOne_surjective

end

end MumfordUpstream.CubicProjectiveExteriorSections
