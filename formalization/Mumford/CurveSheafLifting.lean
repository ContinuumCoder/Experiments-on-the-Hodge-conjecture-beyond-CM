import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mumford.DeligneIntersectionComplex

/-!
# Lifting ordinary sheaf classes on a curve

The kernel sequence of an epimorphism of rational sheaves yields an
actual cohomology lifting whenever the next cohomology of the kernel
vanishes. This is the rational part of the two filtered lifting steps
in the manuscript.
-/

namespace Mumford.CurveSheafLifting

open CategoryTheory Limits Functor Pretriangulated TopologicalSpace
open Mumford.DeligneIntersectionComplex

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) Coeff).isRightAdjoint

local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).CommShift ℤ := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).IsTriangulated := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.IsTriangulated
  infer_instance

private abbrev single (S : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (RationalSheaves S) 0

private def singleTriangle {S : TopCat.{0}} {T : ShortComplex (RationalSheaves S)} (hT : T.ShortExact) :
    Triangle (DerivedCategory.Plus (RationalSheaves S)) :=
  let ι := DerivedCategory.Plus.ι (C := RationalSheaves S)
  let δ : (single S).obj T.X₃ ⟶ ((single S).obj T.X₁)⟦(1 : ℤ)⟧ :=
    ι.preimage (hT.singleδ ≫ ((ι.commShiftIso (1 : ℤ)).inv.app ((single S).obj T.X₁)))
  Triangle.mk ((single S).map T.f) ((single S).map T.g) δ

private theorem singleTriangle_distinguished {S : TopCat.{0}} {T : ShortComplex (RationalSheaves S)} (hT : T.ShortExact) :
    singleTriangle hT ∈ distTriang _ := by
  let ι := DerivedCategory.Plus.ι (C := RationalSheaves S)
  change ι.mapTriangle.obj (singleTriangle hT) ∈ distTriang _
  have h : ι.mapTriangle.obj (singleTriangle hT) ≅ hT.singleTriangle := by
    refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp; rfl) (by simp; rfl) ?_
    let sh := ι.commShiftIso (1 : ℤ)
    let A := (single S).obj T.X₁
    let C := (single S).obj T.X₃
    let δ : C ⟶ A⟦(1 : ℤ)⟧ := ι.preimage (hT.singleδ ≫ sh.inv.app A)
    change (ι.map δ ≫ sh.hom.app A) ≫
      (shiftFunctor (DerivedCategory (RationalSheaves S)) (1 : ℤ)).map (𝟙 (ι.obj A)) =
        (𝟙 (ι.obj C)) ≫ hT.singleδ
    have hs : (shiftFunctor (DerivedCategory (RationalSheaves S)) (1 : ℤ)).map (𝟙 (ι.obj A)) =
        𝟙 ((ι ⋙ shiftFunctor (DerivedCategory (RationalSheaves S)) (1 : ℤ)).obj A) :=
      (shiftFunctor (DerivedCategory (RationalSheaves S)) (1 : ℤ)).map_id _
    rw [hs]
    simp only [δ, Functor.map_preimage, Category.comp_id, Category.id_comp, Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id hT.singleδ
  exact isomorphic_distinguished _ hT.singleTriangle_distinguished _ h

/-- The ordinary cohomology map on a rational sheaf morphism. -/
def sheafCohomologyMap {S : TopCat.{0}} {F G : RationalSheaves S} (u : F ⟶ G) (n : ℤ) :
    rationalSheafCohomology S n F ⟶ rationalSheafCohomology S n G :=
  (rationalHypercohomology S n).map ((single S).map u)

/-- The exact lifting used for (H^1) of both the Tate quotient and
the divisor image once (H^2) of the kernel is zero. -/
theorem sheafCohomologyMap_surjective_of_kernel_vanishes {S : TopCat.{0}} {F G : RationalSheaves S}
    (u : F ⟶ G) [Epi u] (n : ℤ)
    (hk : IsZero (rationalSheafCohomology S (n + 1) (kernel u))) :
    Function.Surjective (sheafCohomologyMap u n).hom := by
  let T := ShortComplex.mk (kernel.ι u) u (kernel.condition u)
  have hT : T.ShortExact := { exact := ShortComplex.kernelSequence_exact u }
  let Γ := derivedRationalGlobalSections S
  let B := Γ.mapTriangle.obj (singleTriangle hT)
  have hB : B ∈ distTriang _ := Γ.map_distinguished _ (singleTriangle_distinguished hT)
  let H := DerivedCategory.Plus.homologyFunctor Coeff n
  let L := (shortComplexOfDistTriangle B.rotate (rot_of_distTriang _ hB)).map H
  have he : L.Exact := H.map_distinguished_exact B.rotate (rot_of_distTriang _ hB)
  have hz : IsZero (H.obj (B.obj₁⟦(1 : ℤ)⟧)) := hk.of_iso
    (((DerivedCategory.Plus.homologyFunctor Coeff 0).shiftIso 1 n (n + 1) (by omega)).app B.obj₁)
  have hp : Epi L.f := (L.exact_iff_epi (hz.eq_of_tgt _ _)).mp he
  exact (ModuleCat.epi_iff_surjective (sheafCohomologyMap u n)).mp hp

/-- A monomorphism induces a surjection on cohomology when the cohomology
of its cokernel vanishes in the same degree. -/
private theorem sheafCohomologyMap_surjective_of_cokernel_vanishes {S : TopCat.{0}}
    {F G : RationalSheaves S} (u : F ⟶ G) [Mono u] (n : ℤ)
    (hc : IsZero (rationalSheafCohomology S n (cokernel u))) :
    Function.Surjective (sheafCohomologyMap u n).hom := by
  let T := ShortComplex.cokernelSequence u
  let : Mono T.f := (inferInstance : Mono u)
  have hT : T.ShortExact := { exact := ShortComplex.cokernelSequence_exact u }
  let Γ := derivedRationalGlobalSections S
  let B := Γ.mapTriangle.obj (singleTriangle hT)
  have hB := Γ.map_distinguished _ (singleTriangle_distinguished hT)
  let H := DerivedCategory.Plus.homologyFunctor Coeff n
  let L := (shortComplexOfDistTriangle B hB).map H
  have hL : L.Exact := H.map_distinguished_exact B hB
  have hz : IsZero (H.obj B.obj₃) := hc
  have hp : Epi L.f := (L.exact_iff_epi (hz.eq_of_tgt _ _)).mp hL
  exact (ModuleCat.epi_iff_surjective (sheafCohomologyMap u n)).mp hp

/-- A morphism whose kernel and cokernel are acyclic in positive degrees
gives a surjection in positive degrees. For the coefficient extension on a
compact curve, the kernel and cokernel are supported at the punctures. -/
theorem sheafCohomologyMap_surjective_of_boundary_vanishing {S : TopCat.{0}}
    {F G : RationalSheaves S} (u : F ⟶ G) (n : ℤ)
    (hk : IsZero (rationalSheafCohomology S (n + 1) (kernel u)))
    (hc : IsZero (rationalSheafCohomology S n (cokernel u))) :
    Function.Surjective (sheafCohomologyMap u n).hom := by
  let a := factorThruImage u
  let b := image.ι u
  let H (k : ℤ) := single S ⋙ rationalHypercohomology S k
  have e₁ : kernel u ≅ kernel a :=
    kernelIsoOfEq (image.fac u).symm ≪≫ kernelCompMono a b
  have e₂ : cokernel u ≅ cokernel b :=
    cokernelIsoOfEq (image.fac u).symm ≪≫ cokernelEpiComp a b
  have ha := sheafCohomologyMap_surjective_of_kernel_vanishes a n (hk.of_iso ((H (n + 1)).mapIso e₁.symm))
  have hb := sheafCohomologyMap_surjective_of_cokernel_vanishes b n (hc.of_iso ((H n).mapIso e₂.symm))
  change Function.Surjective ((H n).map u).hom
  rw [← image.fac u, Functor.map_comp]
  exact hb.comp ha

#print axioms sheafCohomologyMap_surjective_of_kernel_vanishes
#print axioms sheafCohomologyMap_surjective_of_boundary_vanishing

end

end Mumford.CurveSheafLifting
