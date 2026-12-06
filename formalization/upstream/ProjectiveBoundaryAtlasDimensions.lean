import MumfordUpstream.EtaleBoundaryIntersectionCoordinates
import MumfordUpstream.EtaleCoordinateChartDimensions
import MumfordUpstream.SmoothProjectiveIdealPieces
import OAI.AlgebraicGeometry.Resolution.Blowups.Affine.ComplexNaturality
import OAI.AlgebraicGeometry.Resolution.Blowups.Boundary.LocalSmoothness

/-! Scheme-theoretic dimension of every stratum in a projective boundary atlas. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open Mumford.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Resolution.Blowups
open GlobalBoundary.Intersection.Construction
open Global.MonomialBoundaryAtlas.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

private def algOver {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) : affineSchemeOver ℂ S ⟶ affineSchemeOver ℂ R :=
  affineAlgHomOverSpecEquiv ℂ R S f

/-- Every nonempty irreducible component of an actual boundary
intersection has codimension the cardinality of the selected divisors. -/
theorem boundaryAtlas_component_dimension (W : Variety) {β : Type} (D : β → W.carrier.IdealSheafData)
    (L : List (Finset β)) (A : GlobalMonomialBoundaryAtlas W.structureMap D L)
    (s : Finset β) :
    let I := boundaryIntersectionSheaf D s
    ∀ (hSmooth : Smooth (I.subschemeι ≫ W.structureMap)) (c : irreducibleComponents I.subscheme),
      ((smoothProjectiveIdealPresentation W I hSmooth).componentVariety c).complexDimension + s.card =
        W.complexDimension := by
  classical
  dsimp only
  intro hSmooth c
  let I := boundaryIntersectionSheaf D s
  let P := smoothProjectiveIdealPresentation W I hSmooth
  let V := P.componentVariety c
  let x : V.carrier := genericPoint V.carrier
  let y : P.carrier := P.componentInclusion c x
  obtain ⟨u,hu⟩ := exists_point_on_chosen_affine_spec A.opens A.cover (I.subschemeι y)
  let U := A.opens u
  have hxU : I.subschemeι y ∈ U.1 := by
    change I.subschemeι y ∈ U.2.fromSpec.opensRange at hu
    rwa [U.2.opensRange_fromSpec] at hu
  let R := Γ(W.carrier,U.1)
  let : Algebra ℂ R := Smooth.DifferentialIdealSheaf.Construction.affineComplexAlgebra W.structureMap U
  let i₀ : Spec (.of (R ⧸ I.ideal U)) ⟶ P.carrier := I.subschemeCover.f U
  let a₀ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)))
  let : IsOpenImmersion i₀ := I.subschemeCover.openCover.map_prop U
  have hI₀ : i₀ ≫ I.subschemeι = a₀ ≫ U.2.fromSpec := by
    exact (I.subschemeCover_map_subschemeι U).trans (I.glueDataObjι_ι U)
  have hy₀ : y ∈ range i₀ := by
    change y ∈ i₀.opensRange
    rw [Scheme.IdealSheafData.opensRange_subschemeCover_map]
    exact hxU
  obtain ⟨y₀,hy⟩ := hy₀
  let C := ((A.boundary u) (a₀ y₀)).some
  let B := C.carrier
  let : Algebra R B := C.map.toRingHom.toAlgebra
  let : IsScalarTower ℂ R B := IsScalarTower.of_algebraMap_eq (fun a => (C.map.commutes a).symm)
  let q₀ := Spec.map (CommRingCat.ofHom C.map.toRingHom)
  let b := q₀ ≫ U.2.fromSpec
  let : IsOpenImmersion q₀ := C.isOpenImmersion
  let : IsOpenImmersion b := inferInstance
  let : Nonempty (affineSchemeOver ℂ B).left := ⟨C.point⟩
  let : IsIntegral (affineSchemeOver ℂ B).left := isIntegral_of_isOpenImmersion b
  have hBOver : b ≫ W.structureMap = (affineSchemeOver ℂ B).hom := by
    change (algOver C.map).left ≫ U.2.fromSpec ≫ W.structureMap = _
    rw [← Affine.ComplexNaturality.Construction.affineComplexScalars_spec W.structureMap U]
    exact (algOver C.map).w
  let bW : affineSchemeOver ℂ B ⟶ W.toOver := Over.homMk b hBOver
  let : IsOpenImmersion bW.left := inferInstanceAs (IsOpenImmersion b)
  let φ : MvPolynomial C.model.indices ℂ →ₐ[ℂ] B := ⟨C.model.map,C.model.ground⟩
  let φB := algOver φ
  let : Etale φB.left := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr C.model.etale
  have hDimW := complexDimension_eq_of_etale_coordinate_open W bW φB
  let J := (I.ideal U).map (algebraMap R B)
  let H := B ⧸ J
  let : IsScalarTower ℂ (R ⧸ I.ideal U) H :=
    Smooth.TransformedCoordinateHypersurface.Construction.extendedQuotient_scalarTower (I.ideal U)
  let a := Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I.ideal U) H))
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have hPB : IsPullback a q a₀ q₀ :=
    Affine.QuotientBaseChange.Construction.affineQuotient_baseChange_isPullback (S := B) (I.ideal U)
  let : IsOpenImmersion a := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hPB.flip inferInstance
  let m := a ≫ i₀
  let : IsOpenImmersion m := inferInstance
  have hPt : a₀ y₀ = q₀ C.point := C.point_over.symm
  obtain ⟨z,hza,hzq⟩ := Scheme.exists_preimage_of_isPullback hPB y₀ C.point hPt
  have hZ : m z = y := by
    change i₀ (a z) = y
    rw [hza,hy]
  have hMOver : m ≫ P.structureMap = (affineSchemeOver ℂ H).hom := by
    change (a ≫ i₀) ≫ I.subschemeι ≫ W.structureMap = _
    rw [Category.assoc,← Category.assoc i₀,hI₀,← Category.assoc a,
      ← Category.assoc a,hPB.w,Category.assoc]
    change q ≫ b ≫ W.structureMap = _
    rw [hBOver]
    exact (algOver (Ideal.Quotient.mkₐ ℂ J)).w
  let O := m ⁻¹ᵁ P.componentOpen c
  have hzO : z ∈ O := by
    change m z ∈ P.componentOpen c
    have hyOpen : y ∈ P.componentOpen c := by
      change (x : P.componentOpen c).1 ∈ P.componentOpen c
      exact x.2
    exact hZ.symm ▸ hyOpen
  let : Nonempty O.toScheme := ⟨⟨z,hzO⟩⟩
  let n := m ∣_ P.componentOpen c
  let : IsOpenImmersion n := inferInstance
  let : IsIntegral (P.componentOpen c).toScheme := V.property
  let : IsIntegral O.toScheme := isIntegral_of_isOpenImmersion n
  let T : CS := Over.mk (O.ι ≫ (affineSchemeOver ℂ H).hom)
  let : IsIntegral T.left := inferInstanceAs (IsIntegral O.toScheme)
  let nV : T ⟶ V.toOver := Over.homMk n (by
    change (m ∣_ P.componentOpen c) ≫ (P.componentOpen c).ι ≫ P.structureMap = _
    rw [← Category.assoc,morphismRestrict_ι,Category.assoc,hMOver]
    rfl)
  let : IsOpenImmersion nV.left := inferInstanceAs (IsOpenImmersion n)
  let J₀ := Boundary.CountReduction.Construction.boundaryIntersectionIdeal (fun i => C.map (A.equations u i)) s
  have hJ : J = J₀ := by
    change Ideal.map C.map.toRingHom (I.ideal U) = _
    have he := congrArg (Ideal.map C.map.toRingHom)
      (boundaryIntersectionSheaf_local_equations D s U (A.equations u) (fun i _ => A.component u i))
    exact he.trans (by
      change (Boundary.CountReduction.Construction.boundaryIntersectionIdeal (A.equations u) s).map
        C.map.toRingHom = J₀
      rw [Boundary.IntersectionCenters.Construction.boundaryIntersectionIdeal_map]
      rfl)
  have hJProper : J ≠ ⊤ := by
    intro ht
    have hz := (q z).isPrime.ne_top
    apply hz
    have hsub : J ≤ (q z).asIdeal := by
      intro a ha
      change Ideal.Quotient.mk J a ∈ z.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact z.asIdeal.zero_mem
    exact top_unique (ht ▸ hsub)
  have hJ₀ : J₀ ≠ ⊤ := fun h => hJProper (hJ.trans h)
  have hex := exists_etale_boundaryIntersection_coordinates C.model s hJ₀
  change ∃ (F : Finset C.model.indices) (f : MvPolynomial {i : C.model.indices // i ∉ F} ℂ →ₐ[ℂ] B ⧸ J₀),
    F.card = s.card ∧ f.toRingHom.Etale at hex
  rw [← hJ] at hex
  obtain ⟨F,f,hF,hf⟩ := hex
  let fH := algOver f
  let : Etale fH.left := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hf
  let kT : T ⟶ affineSchemeOver ℂ H := Over.homMk O.ι rfl
  let fT := kT ≫ fH
  let : Etale fT.left := inferInstanceAs (Etale (O.ι ≫ fH.left))
  have hDimV := complexDimension_eq_of_etale_coordinate_open V nV fT
  change V.complexDimension + s.card = W.complexDimension
  rw [hDimV,hDimW,← hF]
  rw [Fintype.card_subtype_compl (fun i : C.model.indices => i ∈ F),Fintype.card_coe]
  exact Nat.sub_add_cancel (Finset.card_le_univ F)

#print axioms boundaryAtlas_component_dimension

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
