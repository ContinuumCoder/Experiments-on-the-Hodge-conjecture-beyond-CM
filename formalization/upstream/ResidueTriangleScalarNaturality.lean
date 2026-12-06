import MumfordUpstream.ResidueTriangleNormalization

/-! The comparison on the residue of a distinguished triangle inherits
scalar naturality from the ordinary complement comparison. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MumfordUpstream.DerivedTopCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

private abbrev H := DerivedCategory.Plus.homologyFunctor A 1

theorem residueTriangle_thirdArrow_natural_of_secondArrows
    (R T : Triangle (DerivedCategory.Plus A)) [R.obj₃.IsLE 1] [T.obj₃.IsLE 1] [T.obj₃.IsGE 1]
    [Epi ((H (A := A)).map R.mor₂)]
    (b : R.obj₂ ⟶ T.obj₂) (c : R.obj₃ ⟶ T.obj₃)
    (φ₂ : R.obj₂ ⟶ R.obj₂) (φ₃ : R.obj₃ ⟶ R.obj₃)
    (ψ₂ : T.obj₂ ⟶ T.obj₂) (ψ₃ : T.obj₃ ⟶ T.obj₃)
    (hφ : φ₂ ≫ R.mor₂ = R.mor₂ ≫ φ₃)
    (hψ : ψ₂ ≫ T.mor₂ = T.mor₂ ≫ ψ₃)
    (h : R.mor₂ ≫ c = b ≫ T.mor₂)
    (hb : φ₂ ≫ b = b ≫ ψ₂) :
    φ₃ ≫ c = c ≫ ψ₃ := by
  let F := H (A := A)
  apply hom_ext_top_degree 1
  apply (cancel_epi (F.map R.mor₂)).mp
  rw [← F.map_comp,← F.map_comp]
  apply congrArg F.map
  calc
    _ = (R.mor₂ ≫ φ₃) ≫ c := (Category.assoc _ _ _).symm
    _ = (φ₂ ≫ R.mor₂) ≫ c := congrArg (· ≫ c) hφ.symm
    _ = φ₂ ≫ b ≫ T.mor₂ := (Category.assoc _ _ _).trans (congrArg (φ₂ ≫ ·) h)
    _ = (b ≫ ψ₂) ≫ T.mor₂ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.mor₂) hb)
    _ = b ≫ T.mor₂ ≫ ψ₃ := (Category.assoc _ _ _).trans (congrArg (b ≫ ·) hψ)
    _ = (b ≫ T.mor₂) ≫ ψ₃ := (Category.assoc _ _ _).symm
    _ = (R.mor₂ ≫ c) ≫ ψ₃ := congrArg (· ≫ ψ₃) h.symm
    _ = _ := Category.assoc _ _ _

theorem residueTriangle_thirdArrow_natural
    (R T : Triangle (DerivedCategory.Plus A)) [R.obj₃.IsLE 1] [T.obj₃.IsLE 1] [T.obj₃.IsGE 1]
    [Epi ((H (A := A)).map R.mor₂)]
    (b : R.obj₂ ⟶ T.obj₂) (c : R.obj₃ ⟶ T.obj₃)
    (φ : R ⟶ R) (ψ : T ⟶ T)
    (h : R.mor₂ ≫ c = b ≫ T.mor₂)
    (hb : φ.hom₂ ≫ b = b ≫ ψ.hom₂) :
    φ.hom₃ ≫ c = c ≫ ψ.hom₃ :=
  residueTriangle_thirdArrow_natural_of_secondArrows R T b c φ.hom₂ φ.hom₃ ψ.hom₂ ψ.hom₃
    φ.comm₂.symm ψ.comm₂.symm h hb

#print axioms residueTriangle_thirdArrow_natural

end
end MumfordUpstream.LogarithmicMeridian
