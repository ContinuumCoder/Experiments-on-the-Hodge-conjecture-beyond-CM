import OAI.AlgebraicGeometry.Resolution.Blowups.BoundaryModel.Intersections

/-! The exact number of affine coordinates remaining on an étale boundary intersection. -/

namespace MumfordUpstream

open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev Model := Etale.BoundaryModel.Construction.EtaleBoundaryModel
private abbrev intersectionIdeal {A ι : Type} [CommRing A] (w : ι → A) (B : Finset ι) :=
  Boundary.CountReduction.Construction.boundaryIntersectionIdeal w B

/-- A nonempty coordinate stratum inherits an étale coordinate map with
one independent coordinate removed for each participating divisor. -/
theorem exists_etale_boundaryIntersection_coordinates {k A ι : Type} [CommRing k] [CommRing A]
    [Algebra k A] {w : ι → A} (M : Model k A ι w) (B : Finset ι)
    (hB : intersectionIdeal w B ≠ ⊤) :
    ∃ (C : Finset M.indices) (f : MvPolynomial {i : M.indices // i ∉ C} k →ₐ[k] A ⧸ intersectionIdeal w B),
      C.card = B.card ∧ f.toRingHom.Etale := by
  classical
  let : Algebra (MvPolynomial M.indices k) A := M.map.toAlgebra
  let : Algebra.Etale (MvPolynomial M.indices k) A := RingHom.etale_algebraMap.mp M.etale
  let : IsScalarTower k (MvPolynomial M.indices k) A :=
    IsScalarTower.of_algebraMap_eq (fun c => (M.ground c).symm)
  have hex : ∀ j : B, ∃ s, M.coordinate j.val = some s := by
    intro j
    cases h : M.coordinate j.val with
    | none =>
        have he : w j.val = M.multiplier j.val := by rw [M.equation j.val,h,mul_one]
        have hu : IsUnit (w j.val) := he.symm ▸ M.multiplierUnit j.val
        exact (hB (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j,rfl⟩) hu)).elim
    | some s => exact ⟨s,rfl⟩
  choose s hs using hex
  have hInj : Function.Injective s := by
    intro i j hij
    exact Subtype.ext (M.distinct i.val j.val (s i) (hs i) (by rw [hij]; exact hs j))
  let C := Finset.univ.image s
  have hCard : C.card = B.card := by
    dsimp only [C]
    rw [Finset.card_image_of_injective _ hInj,Finset.card_univ,Fintype.card_coe]
  have hf : (fun j : B => w j.val) = (fun j : B => M.multiplier j.val * M.map (MvPolynomial.X (s j))) := by
    funext j
    simpa only [hs j] using M.equation j.val
  have hI : intersectionIdeal w B =
      Ideal.map M.map (SubsetCoordinateBlowup.Construction.subsetCoordinateIdeal C) := by
    change Ideal.span (Set.range (fun j : B => w j.val)) = _
    rw [BoundaryModel.Intersections.Construction.coordinateIdeal_map_finite_family s M.map,hf]
    exact BoundaryModel.Intersections.Construction.unit_mul_family_span _ _ (fun j => M.multiplierUnit j.val)
  refine ⟨C,?_⟩
  rw [hI]
  let I := SubsetCoordinateBlowup.Construction.subsetCoordinateIdeal (R := k) C
  let Q := MvPolynomial M.indices k ⧸ I
  let T := A ⧸ I.map (algebraMap (MvPolynomial M.indices k) A)
  let : IsScalarTower k Q T :=
    Smooth.TransformedCoordinateHypersurface.Construction.extendedQuotient_scalarTower I
  let : Algebra.Etale Q T := Coordinate.Hypersurface.Construction.etale_quotient_of_etale I
  let e := (Smooth.SubsetCenter.Construction.subsetCoordinateCenterAlgEquiv (R := k) C).symm
  let q := IsScalarTower.toAlgHom k Q T
  have hq : q.toRingHom.Etale := (RingHom.etale_algebraMap (R := Q) (S := T)).mpr inferInstance
  exact ⟨q.comp e.toAlgHom,hCard,RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective e.bijective) hq⟩

#print axioms exists_etale_boundaryIntersection_coordinates

end
end MumfordUpstream
