import Mumford.CubicNativeLaurentTop
import Mumford.CubicToricZeroPoleH2

/-! The sixth coefficient module identifies with the degree-five
native logarithmic sections on each maximal affine Newton chart. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry KaehlerDifferential

noncomputable section
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

private abbrev topCoefficientSections (a : Fin 29) :=
  Γ(zeroPoleCoefficient 5, openFace (maximalFace a))

private abbrev NewtonLogTopSections (a : Fin 29) :=
  Submodule.span (MvPolynomial (Fin 5) ℂ) (Set.range (nativeMixedTopBasis a (chartBoundaryIndices a)))

private def topSectionLaurent (a : Fin 29) (x : topCoefficientSections a) : LaurentRing :=
  AddMonoidAlgebra.ofCoeff (RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight 5) (maximalFace a) x)

def topCoefficientSectionToLog (a : Fin 29) (x : topCoefficientSections a) : NewtonLogTopSections a :=
  ⟨nativeLaurentTorusEquiv a (topSectionLaurent a x) • originalTorusVolume a,
    (originalLaurentTop_zeroPole_iff a _).mpr fun u hu j => by
      have h := RayHeight.toricCoefficientSectionExpansion_support (zeroPoleHeight 5)
        (maximalFace a) x u hu ((chart a).point j)
        (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      simpa only [zeroPoleHeight_cast] using h⟩

theorem topCoefficientSectionToLog_bijective (a : Fin 29) :
    Function.Bijective (topCoefficientSectionToLog a) := by
  constructor
  · intro x y he
    have h := (originalLaurentTop_bijective a).injective (congrArg Subtype.val he)
    exact (RayHeight.toricCoefficientSectionExpansion_injective _ _) (congrArg AddMonoidAlgebra.coeff h)
  · intro ω
    obtain ⟨g,hg⟩ := (originalLaurentTop_bijective a).surjective ω.val
    change nativeLaurentTorusEquiv a g • originalTorusVolume a = ω.val at hg
    have hBound := (originalLaurentTop_zeroPole_iff a g).mp (hg ▸ ω.property)
    have hSupports : RayHeight.coefficientSupportsFace (zeroPoleHeight 5) (maximalFace a) g.coeff := by
      intro u hu p hp
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
      rw [zeroPoleHeight_cast]
      exact hBound u hu j
    obtain ⟨x,hx⟩ := RayHeight.exists_toricCoefficientSectionExpansion _ _ _ hSupports
    refine ⟨x,Subtype.ext ?_⟩
    change nativeLaurentTorusEquiv a (topSectionLaurent a x) • originalTorusVolume a = ω.val
    rw [topSectionLaurent,hx,AddMonoidAlgebra.ofCoeff_coeff]
    exact hg

def topCoefficientSectionEquivLog (a : Fin 29) : topCoefficientSections a ≃+ NewtonLogTopSections a := by
  let f : topCoefficientSections a →+ NewtonLogTopSections a :=
    { toFun := topCoefficientSectionToLog a
      map_zero' := by
        apply Subtype.ext
        simp [topCoefficientSectionToLog,topSectionLaurent]
      map_add' := fun x y => by
        apply Subtype.ext
        simp only [topCoefficientSectionToLog,Submodule.coe_add,topSectionLaurent,map_add,
          AddMonoidAlgebra.ofCoeff_add,add_smul] }
  exact AddEquiv.ofBijective f (topCoefficientSectionToLog_bijective a)

#print axioms topCoefficientSectionToLog_bijective

end
end Mumford.Cubic.Toric
