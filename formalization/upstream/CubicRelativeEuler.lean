import OAI.AlgebraicGeometry.Quotients.FiniteDescent.ProjectiveCoordinatesApp
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.TensorPullbackFunctor
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.MapCoverEquality
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.UnderlyingAdditiveSheafExactness
import OAI.AlgebraicGeometry.SheafCohomology.Exact
import OAI.AlgebraicGeometry.SheafCohomology.Projective.BaseCechAllDegrees
import OAI.AlgebraicGeometry.SheafCohomology.Projective.InvertibleFinitePresentation
import OAI.AlgebraicGeometry.SheafCohomology.Projective.LaurentDimensions
import OAI.AlgebraicGeometry.SheafCohomology.Projective.TwistShiftIso

/-! # Relative coordinate Euler acyclicity on the affine base charts -/

namespace MumfordUpstream.CubicRelativeEuler

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.ProjectiveCoordinatesApp.Construction
open OAI.AlgebraicGeometry.SheafCohomology OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

universe u
variable (R : Type u) [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{u}) : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
local instance (X : Scheme.{u}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

abbrev relativeProjectiveFour := Proj (MvPolynomial.homogeneousSubmodule (Fin 5) R)
abbrev relativeTwist (d : ℤ) :=
  TwistPowers.MvPolynomial.coordinateHyperplaneTwist (R := R) (0 : Fin 5) d
abbrev relativeChart (i : Fin 5) : (relativeProjectiveFour R).Opens :=
  MvPolynomialClosure.MvPolynomial.coordinateOpen (R := R) i

theorem relativeChartCover : IsOpenCover (relativeChart R) :=
  IsOpenCover.mk (MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top (R := R))

/-- The Laurent Čech vanishing on projective four-space over any affine ring.
The entire affine chart and the punctured affine overlap are allowed bases. -/
theorem relativeTwist_acyclic (d : ℤ) (hd₀ : -5 < d) (hd₁ : d < 0) (n : ℕ) :
    Subsingleton (AffineH.Projective.H (relativeTwist R d) n) := by
  let M := relativeTwist R d
  let π := MvPolynomialClosure.MvPolynomial.homogeneousProjπ (R := R) (σ := Fin 5)
  let U := StandardCech.MvPolynomial.coordinateOpenCover (R := R) (σ := Fin 5)
  let : M.IsQuasicoherent := InvertibleFinitePresentation.invertible_quasicoherent
    (TwistPowers.MvPolynomial.coordinateHyperplaneTwist_isInvertible (R := R) (0 : Fin 5) d)
  let e := BaseCechAllDegrees.orderedBaseCechHomologyAffineHLinearEquiv π M U
    (IsOpenCover.mk (StandardCech.MvPolynomial.iSup_coordinateOpenCover_eq_top (R := R) (σ := Fin 5)))
    (StandardCech.MvPolynomial.coordinateOpenCover_isAffineOpen (R := R)) n
  let h := (HomologicalComplex.homologyFunctor _ (.up ℕ) n).mapIso
    (TwistCech.MvPolynomial.coordinateHyperplaneTwistOrderedBaseCechComplexIso (R := R) (0 : Fin 5) d ≪≫
      TwistCechWeights.MvPolynomial.coordinateHomogeneousLaurentOrderedCechComplexIso (R := R) (0 : Fin 5) d)
  have hLaurent : Subsingleton
      ((TwistCechWeights.MvPolynomial.coordinateHomogeneousLaurentOrderedCechComplex (R := R) (0 : Fin 5) d).homology n) := by
    cases n with
    | zero =>
      exact LaurentZeroNegative.MvPolynomial.homogeneousLaurentHZero_subsingleton_of_neg (R := R) (0 : Fin 5) d hd₁
    | succ n =>
      exact LaurentDimensions.MvPolynomial.coordinateHomogeneousLaurentPositiveHomology_subsingleton_of_degree_gt
        (R := R) (0 : Fin 5) d n (by simpa using hd₀)
  refine ⟨fun a b => (e.symm.trans h.toLinearEquiv).injective ?_⟩
  exact @Subsingleton.elim _ hLaurent _ _

private abbrev X := relativeProjectiveFour R
private abbrev O := Line.Bundles.structureModule (X R)
private abbrev N := relativeTwist R (-2)
private abbrev L := relativeTwist R (-1)
private abbrev P := ProjectiveCoordinates.bundle (R := R) (0 : Fin 5)
private abbrev s (i : Fin 5) := ProjectiveCoordinates.sectionHom (R := R) (0 : Fin 5) i

private def negativeBundle : Line.Bundles.LineBundle (X R) where
  sheaf := N R
  locallyTrivial x := by
    obtain ⟨i, hi⟩ := (relativeChartCover R).exists_mem x
    refine ⟨relativeChart R i, hi, ⟨?_⟩⟩
    exact ((Scheme.Modules.restrictFunctorIsoPullback (relativeChart R i).ι).symm.app (N R)) ≪≫
      TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := R) i 0 (-2)

private abbrev T := (LineBundle.TensorEquivalence.lineBundleTensorEquivalence (negativeBundle R)).functor

private def src : (T R).obj (O R) ≅ N R :=
  (Iso.refl (N R) ⊗ᵢ (TensorSections.monoidalUnitObjIso (X R)).symm) ≪≫ ρ_ (N R)

private def dst : (T R).obj (P R).sheaf ≅ L R := by
  let I := IdealModule.idealModule (SpaceHyperplane.MvPolynomial.coordinateHyperplaneι (R := R) (0 : Fin 5))
  change (L R ⊗ I) ⊗ (P R).sheaf ≅ L R
  exact α_ (L R) I (P R).sheaf ≪≫
    (Iso.refl (L R) ⊗ᵢ TwistShiftIso.MvPolynomial.coordinateHyperplaneBaseCancellationIso (R := R) (0 : Fin 5)) ≪≫
    ρ_ (L R)

private def eulerEntry (i : Fin 5) : N R ⟶ L R :=
  (src R).inv ≫ (T R).map (s R i) ≫ (dst R).hom

private theorem eulerEntry_isIso (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (relativeChart R i).ι).map (eulerEntry R i)) := by
  let f := (relativeChart R i).ι
  let F := Scheme.Modules.pullback f
  have hs : IsIso (F.map (s R i)) := by
    let hnon := Ample.LineBundles.sectionNonvanishing (s R i)
    have h : hnon = relativeChart R i := ProjectiveCoordinates.sectionHom_nonvanishing (R := R) 0 i
    have h' : IsIso (Ample.LineBundles.pullbackSection hnon.ι (s R i)) := inferInstance
    rw [h] at h'
    exact (Section.Nonvanishing.isIso_pullbackSection_iff _ _).mp h'
  let : IsIso (F.map (s R i)) := hs
  let U := (LineBundle.TensorEquivalence.lineBundleTensorEquivalence ((negativeBundle R).pullback f)).functor
  have hT : IsIso (F.map ((T R).map (s R i))) :=
    (NatIso.isIso_map_iff (LineBundle.TensorPullbackFunctor.lineBundleTensorPullbackFunctorIso f (negativeBundle R))
      (s R i)).mpr (U.map_isIso (F.map (s R i)))
  let t : (T R).obj (O R) ⟶ (T R).obj (P R).sheaf := (T R).map (s R i)
  let : IsIso (F.map t) := hT
  have hm : F.map (eulerEntry R i) = F.map (src R).inv ≫ F.map t ≫ F.map (dst R).hom := by
    change F.map ((src R).inv ≫ t ≫ (dst R).hom) = _
    exact (F.map_comp _ _).trans (congrArg (F.map (src R).inv ≫ ·) (F.map_comp t (dst R).hom))
  change IsIso (F.map (eulerEntry R i))
  rw [hm]
  infer_instance

private abbrev summands : Fin 5 → (X R).Modules := fun _ => L R

abbrev relativeEulerSummands := summands R
abbrev relativeNegativeBundle := negativeBundle R
abbrev relativeNegativeTwist := T R
abbrev relativeEulerSourceIso := src R
abbrev relativeEulerTargetIso := dst R
abbrev relativeEulerComponent := eulerEntry R

theorem relativeEulerComponent_pullback_isIso (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (relativeChart R i).ι).map (relativeEulerComponent R i)) :=
  eulerEntry_isIso R i

def relativeEulerMap : N R ⟶ ⨁ summands R := biproduct.lift (eulerEntry R)

instance relativeEulerMap_mono : Mono (relativeEulerMap R) where
  right_cancellation {_} g h e := by
    apply Module.MapCoverEquality.moduleMap_eq_of_pullback_cover (relativeChart R) (relativeChartCover R).exists_mem
    intro i
    let F := Scheme.Modules.pullback (relativeChart R i).ι
    have hc : relativeEulerMap R ≫ biproduct.π (summands R) i = eulerEntry R i := biproduct.lift_π _ _
    have hi : g ≫ eulerEntry R i = h ≫ eulerEntry R i := by
      rw [← hc, ← Category.assoc, ← Category.assoc, e]
    let : IsIso (F.map (eulerEntry R i)) := eulerEntry_isIso R i
    apply (cancel_mono (F.map (eulerEntry R i))).mp
    simpa only [Functor.map_comp] using congrArg F.map hi

/-- The native module-sheaf cokernel of the relative coordinate Euler map. -/
def relativeEulerCokernel := cokernel (relativeEulerMap R)

private theorem relativeEulerMiddle_acyclic (n : ℕ) :
    Subsingleton (AffineH.Projective.H (⨁ summands R) n) := by
  let F := AffineH.Projective.zariskiFunctor (X R) n
  change Subsingleton (F.obj (⨁ summands R))
  apply AddCommGrpCat.isZero_iff_subsingleton.mp
  apply (IsZero.iff_id_eq_zero _).mpr
  have hz (i : Fin 5) : IsZero (F.obj (summands R i)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr (relativeTwist_acyclic R (-1) (by decide) (by decide) n)
  rw [← F.map_id, ← biproduct.total, F.map_sum]
  exact Finset.sum_eq_zero (fun i _ => by
    rw [F.map_comp, (hz i).eq_of_tgt (F.map (biproduct.π (summands R) i)) 0, zero_comp])

theorem relativeEulerCokernel_acyclic (n : ℕ) :
    Subsingleton (AffineH.Projective.H (relativeEulerCokernel R) n) := by
  let f := relativeEulerMap R
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hs : S.ShortExact := ⟨ShortComplex.cokernelSequence_exact f⟩
  let F := UnderlyingAdditiveSheafExactness.ModuleSheaf.toSheaf (X R)
  have hS := hs.map_of_exact F
  let : Subsingleton (Sheaf.H (S.map F).X₂ n) := relativeEulerMiddle_acyclic R n
  let : Subsingleton (Sheaf.H (S.map F).X₁ (n + 1)) := relativeTwist_acyclic R (-2) (by decide) (by decide) (n + 1)
  change Subsingleton (Sheaf.H (S.map F).X₃ n)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := Exact.CategoryTheory.Sheaf.H.longSequence_exact₃_explicit hS n (n + 1) rfl x
    (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact hy.symm

/-- Any short exact extension of the two relative Euler model sheaves is
acyclic over the entire affine base. -/
theorem relativeEulerExtension_acyclic {S : ShortComplex (X R).Modules} (hS : S.ShortExact)
    (e₁ : S.X₁ ≅ relativeEulerCokernel R) (e₃ : S.X₃ ≅ relativeTwist R (-2)) (n : ℕ) :
    Subsingleton (AffineH.Projective.H S.X₂ n) := by
  let F := AffineH.Projective.zariskiFunctor (X R) n
  let G := UnderlyingAdditiveSheafExactness.ModuleSheaf.toSheaf (X R)
  have h₁ : Subsingleton (AffineH.Projective.H S.X₁ n) := by
    let : Subsingleton (F.obj (relativeEulerCokernel R)) := relativeEulerCokernel_acyclic R n
    exact ⟨fun x y => (ConcreteCategory.bijective_of_isIso (F.mapIso e₁).hom).1 (Subsingleton.elim _ _)⟩
  have h₃ : Subsingleton (AffineH.Projective.H S.X₃ n) := by
    let : Subsingleton (F.obj (relativeTwist R (-2))) := relativeTwist_acyclic R (-2) (by decide) (by decide) n
    exact ⟨fun x y => (ConcreteCategory.bijective_of_isIso (F.mapIso e₃).hom).1 (Subsingleton.elim _ _)⟩
  exact Exact.CategoryTheory.Sheaf.H.subsingleton_H_X₂_of_shortExact (hS.map_of_exact G) n h₁ h₃

#print axioms relativeTwist_acyclic
#print axioms relativeEulerCokernel_acyclic
#print axioms relativeEulerExtension_acyclic

end

end MumfordUpstream.CubicRelativeEuler
