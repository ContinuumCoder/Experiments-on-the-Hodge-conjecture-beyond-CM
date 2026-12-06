import MumfordUpstream.DerivedTopCohomology

/-! Identification of the residue and ordinary localization triangles from
their normalized map on the first cohomology sheaf. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MumfordUpstream.DerivedTopCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

private abbrev H := DerivedCategory.Plus.homologyFunctor A 1

/-- A normalized comparison in degree one fixes the third arrow of a
comparison of distinguished triangles. The source cone has cohomology only
through degree one and the target cone only in degree one. -/
theorem exists_normalizedResidueTriangleComparison
    (T₁ T₂ : Triangle (DerivedCategory.Plus A))
    (hT₁ : T₁ ∈ distTriang _) (hT₂ : T₂ ∈ distTriang _)
    [T₁.obj₃.IsLE 1] [T₂.obj₃.IsLE 1] [T₂.obj₃.IsGE 1]
    [Epi ((H (A := A)).map T₁.mor₂)]
    (a : T₁.obj₁ ⟶ T₂.obj₁) (b : T₁.obj₂ ⟶ T₂.obj₂) (c : T₁.obj₃ ⟶ T₂.obj₃)
    (hab : T₁.mor₁ ≫ b = a ≫ T₂.mor₁)
    (hbc : (H (A := A)).map T₁.mor₂ ≫ (H (A := A)).map c =
      (H (A := A)).map b ≫ (H (A := A)).map T₂.mor₂) :
    ∃ m : T₁ ⟶ T₂, m.hom₁ = a ∧ m.hom₂ = b ∧ m.hom₃ = c := by
  let m := completeDistinguishedTriangleMorphism T₁ T₂ hT₁ hT₂ a b hab
  refine ⟨m,rfl,rfl,?_⟩
  apply hom_ext_top_degree 1
  apply (cancel_epi ((H (A := A)).map T₁.mor₂)).mp
  rw [← Functor.map_comp,m.comm₂,Functor.map_comp]
  exact hbc.symm

#print axioms exists_normalizedResidueTriangleComparison

end
end MumfordUpstream.LogarithmicMeridian
