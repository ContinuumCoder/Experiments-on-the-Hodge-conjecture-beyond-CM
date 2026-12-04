import Mumford.CubicNativeLaurentFour
import Mumford.CubicToricZeroPoleH2

/-! Actual sections of the coefficient modules identify with the
regular native logarithmic four-forms on each maximal affine chart. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry KaehlerDifferential

noncomputable section
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

private abbrev fourCoefficientSections (a : Fin 29) :=
  ∀ k : Fin 5, Γ(zeroPoleCoefficient (fourHeightIndex k), openFace (maximalFace a))

private abbrev NewtonLogFourSections (a : Fin 29) :=
  Submodule.span (MvPolynomial (Fin 5) ℂ) (Set.range (nativeMixedFourBasis a (chartBoundaryIndices a)))

private def fourSectionLaurent (a : Fin 29) (x : fourCoefficientSections a) (k : Fin 5) : LaurentRing :=
  AddMonoidAlgebra.ofCoeff
    (RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight (fourHeightIndex k)) (maximalFace a) (x k))

def fourCoefficientSectionToLog (a : Fin 29) (x : fourCoefficientSections a) : NewtonLogFourSections a :=
  ⟨originalLaurentFour a (fourSectionLaurent a x), (originalLaurentFour_zeroPole_iff a _).mpr fun k u hu j => by
    have h := RayHeight.toricCoefficientSectionExpansion_support (zeroPoleHeight (fourHeightIndex k))
      (maximalFace a) (x k) u hu ((chart a).point j)
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    simpa only [zeroPoleHeight_cast] using h⟩

theorem fourCoefficientSectionToLog_bijective (a : Fin 29) :
    Function.Bijective (fourCoefficientSectionToLog a) := by
  constructor
  · intro x y he
    have hLaurent := (originalLaurentFour_bijective a).injective (congrArg Subtype.val he)
    funext k
    exact (RayHeight.toricCoefficientSectionExpansion_injective _ _)
      (congrArg AddMonoidAlgebra.coeff (congrFun hLaurent k))
  · intro ω
    obtain ⟨g,hg⟩ := (originalLaurentFour_bijective a).surjective ω.val
    have hBound := (originalLaurentFour_zeroPole_iff a g).mp (hg ▸ ω.property)
    have hSupports (k : Fin 5) :
        RayHeight.coefficientSupportsFace (zeroPoleHeight (fourHeightIndex k)) (maximalFace a) (g k).coeff := by
      intro u hu p hp
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
      rw [zeroPoleHeight_cast]
      exact hBound k u hu j
    choose x hx using fun k => RayHeight.exists_toricCoefficientSectionExpansion _ _ _ (hSupports k)
    refine ⟨x,Subtype.ext ?_⟩
    change originalLaurentFour a (fourSectionLaurent a x) = ω.val
    rw [← hg]
    congr 1
    funext k
    unfold fourSectionLaurent
    rw [hx k,AddMonoidAlgebra.ofCoeff_coeff]

def fourCoefficientSectionEquivLog (a : Fin 29) : fourCoefficientSections a ≃+ NewtonLogFourSections a := by
  let f : fourCoefficientSections a →+ NewtonLogFourSections a :=
    { toFun := fourCoefficientSectionToLog a
      map_zero' := by
        apply Subtype.ext
        simp [fourCoefficientSectionToLog,fourSectionLaurent,originalLaurentFour]
      map_add' := fun x y => by
        apply Subtype.ext
        simp only [fourCoefficientSectionToLog,Submodule.coe_add,originalLaurentFour,fourSectionLaurent]
        simp only [Pi.add_apply,map_add,AddMonoidAlgebra.ofCoeff_add,
          add_smul,Finset.sum_add_distrib] }
  exact AddEquiv.ofBijective f (fourCoefficientSectionToLog_bijective a)

#print axioms fourCoefficientSectionToLog_bijective

end
end Mumford.Cubic.Toric
