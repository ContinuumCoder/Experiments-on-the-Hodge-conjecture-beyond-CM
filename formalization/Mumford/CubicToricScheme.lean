import Mumford.CubicToricFaceOpen

/-! The actual affine schemes of the Newton fan glue along their
common ray faces. The local directedness follows from a product
identity on the coordinate monomials defining the overlaps. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open scoped Matrix

noncomputable section
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

private theorem localizationCharacter_add_inter_union (a : Fin 29) (S T : Finset (Fin 5)) :
    localizationCharacter a S + localizationCharacter a T =
      localizationCharacter a (S ∩ T) + localizationCharacter a (S ∪ T) := by
  apply Function.LeftInverse.injective (g := chartCharacterOfPowers a)
    (fun u => chartCharacterOfPowers_characterPowers a u)
  have hAdd (U V : Finset (Fin 5)) :
      chartCharacterPowers a (localizationCharacter a U + localizationCharacter a V) =
        fun i => (if i ∈ U then 0 else 1) + (if i ∈ V then 0 else 1) := by
    rw [chartCharacterPowers,mulVec_add,← chartCharacterPowers,← chartCharacterPowers,
      chartCharacterPowers_localization,chartCharacterPowers_localization]
    rfl
  rw [hAdd,hAdd]
  funext i
  by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;> simp [hi,hj]

private theorem faceIndices_inter (a : Fin 29) (S T : NewtonFace) :
    faceIndices a (faceInter S T) = faceIndices a S ∩ faceIndices a T := by
  ext i
  simp [faceIndices,faceInter]

private theorem faceMonomial_mul (a : Fin 29) (S T U : Finset (Fin 5)) :
    faceMonomial a S U * faceMonomial a T U =
      faceMonomial a (S ∩ T) U * faceMonomial a (S ∪ T) U := by
  simp only [faceMonomial,AddMonoidAlgebra.single_mul_single,mul_one]
  exact congrArg (fun c => AddMonoidAlgebra.single c (1 : ℂ))
    (Subtype.ext (localizationCharacter_add_inter_union a S T))

theorem rayFaceDenominator_inter_not_mem (a : Fin 29) (S T U : NewtonFace)
    (ha : U ≤ maximalFace a) (x : PrimeSpectrum (NewtonFaceRing U))
    (hS : rayFaceDenominator a S U ha ∉ x.asIdeal)
    (hT : rayFaceDenominator a T U ha ∉ x.asIdeal) :
    rayFaceDenominator a (faceInter S T) U ha ∉ x.asIdeal := by
  let e := rayRingFaceEquiv a U ha
  have he : rayFaceDenominator a S U ha * rayFaceDenominator a T U ha =
      rayFaceDenominator a (faceInter S T) U ha *
        e.symm (faceMonomial a (faceIndices a S ∪ faceIndices a T) (faceIndices a U)) := by
    apply e.injective
    simp only [map_mul,rayFaceDenominator,e,RingEquiv.apply_symm_apply,faceIndices_inter]
    exact faceMonomial_mul _ _ _ _
  intro hBad
  have hprod : rayFaceDenominator a S U ha * rayFaceDenominator a T U ha ∈ x.asIdeal := by
    rw [he]
    exact Ideal.mul_mem_right _ _ hBad
  exact (x.isPrime.mem_or_mem hprod).elim hS hT

instance newtonFaceScheme_openImmersion {S T : NewtonFace} (f : S ⟶ T) :
    IsOpenImmersion (newtonFaceScheme.map f) := by
  obtain ⟨a,ha⟩ := T.property
  exact rayFaceSpec_openImmersion a (leOfHom f) ha

instance newtonFaceScheme_locallyDirected : (newtonFaceScheme ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro S T U f g x y h
  change (newtonFaceScheme.map f) x = (newtonFaceScheme.map g) y at h
  obtain ⟨a,ha⟩ := U.property
  let z : PrimeSpectrum (NewtonFaceRing U) := newtonFaceScheme.map f x
  have hS : z ∈ Set.range (PrimeSpectrum.comap (rayRingRestriction (leOfHom f))) := ⟨x,rfl⟩
  have hT : z ∈ Set.range (PrimeSpectrum.comap (rayRingRestriction (leOfHom g))) := ⟨y,h.symm⟩
  rw [rayFaceSpec_range a (leOfHom f) ha] at hS
  rw [rayFaceSpec_range a (leOfHom g) ha] at hT
  let L := faceInter S T
  let fL : L ⟶ S := homOfLE (faceInter_le_left S T)
  let gL : L ⟶ T := homOfLE (faceInter_le_right S T)
  have hInter := rayFaceDenominator_inter_not_mem a S T U ha z hS hT
  have hRange : z ∈ Set.range (PrimeSpectrum.comap (rayRingRestriction (leOfHom (fL ≫ f)))) := by
    rw [rayFaceSpec_range a (leOfHom (fL ≫ f)) ha]
    exact hInter
  obtain ⟨w,hw⟩ := hRange
  change (newtonFaceScheme.map (fL ≫ f)) w = z at hw
  have h' : (newtonFaceScheme.map (gL ≫ g)) w = z := by
    rw [Subsingleton.elim (gL ≫ g) (fL ≫ f)]
    exact hw
  rw [Functor.map_comp,Scheme.Hom.comp_apply] at hw h'
  refine ⟨L,fL,gL,w,?_ ,?_⟩
  · exact (newtonFaceScheme.map f).isOpenEmbedding.injective hw
  · exact (newtonFaceScheme.map g).isOpenEmbedding.injective (h'.trans h)

/-- The scheme obtained by gluing all affine ray faces with their
literal common-face restrictions. -/
def witnessNewtonScheme : Scheme := colimit newtonFaceScheme

def witnessNewtonFaceOpen (S : NewtonFace) : newtonFaceScheme.obj S ⟶ witnessNewtonScheme :=
  colimit.ι newtonFaceScheme S

instance (S : NewtonFace) : IsOpenImmersion (witnessNewtonFaceOpen S) := by
  exact (inferInstance : IsOpenImmersion (colimit.ι newtonFaceScheme S))

#print axioms newtonFaceScheme_locallyDirected
#print axioms witnessNewtonScheme

end
end Mumford.Cubic.Toric
