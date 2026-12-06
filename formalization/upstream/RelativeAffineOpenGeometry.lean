import MumfordUpstream.CompactSNCNeighborhood
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.AffineOpenDifferential

/-! An affine neighborhood of a closed smooth stratum gives the
ordinary quotient by that stratum's ideal of sections. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem idealAffineOpen_comp_ι {X : Scheme.{0}} (I : X.IdealSheafData) (U : X.affineOpens) :
    I.subschemeCover.f U ≫ I.subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ U.2.fromSpec :=
  (I.subschemeCover_map_subschemeι U).trans (I.glueDataObjι_ι U)

theorem range_idealAffineOpen_comp_ι {X : Scheme.{0}} (I : X.IdealSheafData) (U : X.affineOpens) :
    range (I.subschemeCover.f U ≫ I.subschemeι) = (U.1 : Set X) ∩ range I.subschemeι := by
  have h : range (I.glueDataObjι U ≫ U.1.ι) = (I.support : Set X) ∩ U :=
    I.range_glueDataObjι_ι_eq_support_inter U
  exact (congrArg (fun f : I.glueDataObj U ⟶ X => range f) (I.subschemeCover_map_subschemeι U)).trans
    (h.trans (Set.inter_comm _ _ |>.trans (congrArg ((U.1 : Set X) ∩ ·) I.range_subschemeι.symm)))

/-- The affine quotient maps openly into the single intersection piece
met by the affine open. -/
theorem exists_idealAffineOpenFactor {X T : Scheme.{0}}
    (I : X.IdealSheafData) (U : X.affineOpens) (k : T ⟶ I.subscheme) [IsOpenImmersion k]
    (hk : (U.1 : Set X) ∩ range I.subschemeι ⊆ range (k ≫ I.subschemeι)) :
    ∃ j : Spec (.of (Γ(X,U.1) ⧸ I.ideal U)) ⟶ T,
      IsOpenImmersion j ∧
      j ≫ k ≫ I.subschemeι =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ U.2.fromSpec := by
  let v := I.subschemeCover.f U
  have hv : range v ⊆ range k := by
    rintro x ⟨z,rfl⟩
    have hx : I.subschemeι (v z) ∈ (U.1 : Set X) ∩ range I.subschemeι :=
      (range_idealAffineOpen_comp_ι I U).le ⟨z,rfl⟩
    obtain ⟨p,hp⟩ := hk hx
    exact ⟨p,I.subschemeι.isClosedEmbedding.injective hp⟩
  let j := IsOpenImmersion.lift k v hv
  have hj : j ≫ k = v := IsOpenImmersion.lift_fac _ _ _
  let : IsOpenImmersion (j ≫ k) := hj ▸ inferInstanceAs (IsOpenImmersion v)
  exact ⟨j,IsOpenImmersion.of_comp j k,by rw [← Category.assoc,hj,idealAffineOpen_comp_ι]⟩

/-- Domain and smooth-algebra instances on a nonempty actual affine
open in a complex variety. -/
theorem affineVarietyOpen_ringProperties (S : Variety) {R : CommRingCat.{0}}
    [Algebra ℂ R] (j : Spec R ⟶ S.carrier) [IsOpenImmersion j] [Nonempty (Spec R)]
    (hj : j ≫ S.structureMap = Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) :
    IsDomain R ∧ Algebra.Smooth ℂ R := by
  let : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion j
  constructor
  · exact Function.Injective.isDomain (Scheme.ΓSpecIso R).inv.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).injective
  · exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)
      (φ := CommRingCat.ofHom (algebraMap ℂ R))).mp
      (hj ▸ inferInstanceAs (Smooth (j ≫ S.structureMap))))

/-- The generic differential rank of an affine open ring is the
dimension of the variety in its native complex manifold atlas. -/
theorem affineVarietyOpen_genericDifferentialRank (S : Variety)
    {R : Type} [CommRing R] [Algebra ℂ R] [IsDomain R] [Algebra.Smooth ℂ R]
    (j : affineSchemeOver ℂ R ⟶ S.toOver) [IsOpenImmersion j.left] (x : affineComplexPoints R) :
    genericDifferentialRank ℂ R = S.complexDimension := by
  let : IsIntegral S.toOver.left := inferInstanceAs (IsIntegral S.carrier)
  let : Smooth S.toOver.hom := inferInstanceAs (Smooth S.structureMap)
  let A := CommAlgCat.of ℂ R
  let L := mfderiv 𝓘(ℂ, Fin (genericDifferentialRank ℂ A) → ℂ) 𝓘(ℂ, S.analyticModel)
    (SchemePointHomeomorphs.schemeComplexPoints.affinePointMap A j) x
  have h : Function.Bijective L := AffineOpenDifferential.mfderiv_affinePointMap_bijective A j x
  have hDim := (LinearEquiv.ofBijective L.toLinearMap h).finrank_eq
  change Module.finrank ℂ (Fin (genericDifferentialRank ℂ R) → ℂ) =
    Module.finrank ℂ S.analyticModel at hDim
  simpa only [Module.finrank_fin_fun] using hDim

#print axioms exists_idealAffineOpenFactor
#print axioms affineVarietyOpen_ringProperties
#print axioms affineVarietyOpen_genericDifferentialRank

end
end MumfordUpstream.RelativeBoundaryCoordinates
