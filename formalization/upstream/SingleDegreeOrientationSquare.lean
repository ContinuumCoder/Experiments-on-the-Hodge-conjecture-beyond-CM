import MumfordUpstream.CubicSupportRegularUniqueness
import Mumford.SingleDegreeNormalization

/-! An orientation compatibility checked on the single nonzero
cohomology sheaf determines the derived comparison. -/

namespace MumfordUpstream

open CategoryTheory
open Mumford.SingleDegreeNormalization CubicSupportRegularUniqueness

noncomputable section

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A] (n : ℤ)

private abbrev S := DerivedCategory.Plus.singleFunctor A n
private abbrev H := DerivedCategory.Plus.homologyFunctor A n
private abbrev J := singleCohomologyIso A n

/-- The square for orienting two pure support complexes follows from the
same square on their actual cohomology objects. -/
theorem singleDegreeOrientationSquare {P Q : A} {K L : DerivedCategory.Plus A}
    (a : (S n).obj P ≅ K) (b : (S n).obj Q ≅ L) (f : P ⟶ Q) (g : K ⟶ L)
    (h : (J n).inv.app P ≫ (H n).map a.hom ≫ (H n).map g =
      f ≫ (J n).inv.app Q ≫ (H n).map b.hom) :
    a.hom ≫ g = (S n).map f ≫ b.hom := by
  apply hom_ext_of_single n (Iso.refl _) b.symm
  apply (cancel_epi ((J n).inv.app P)).mp
  have hf : f ≫ (J n).inv.app Q = (J n).inv.app P ≫ (H n).map ((S n).map f) :=
    (J n).inv.naturality f
  rw [(H n).map_comp,(H n).map_comp,h,reassoc_of% hf]

#print axioms singleDegreeOrientationSquare

end
end MumfordUpstream
