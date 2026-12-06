import MumfordUpstream.FlatFibreCycleSupport
import MumfordUpstream.CurveFlatFamilyOpenRestriction
import OAI.AlgebraicGeometry.Divisors.LineBundles.Open.GradedOverRestriction

/-! A principal equation on an open neighborhood of a fibre certifies
which total-family supports can contribute to its fundamental cycle. -/

namespace MumfordUpstream.PolynomialFlatFibreFundamentalCycle

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.CurveFlatFamilyFundamentalCycle
open MumfordUpstream.PolynomialFibrePrincipalOpen
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Open.GradedOverRestriction.BundleCycles
open scoped Polynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev Line := Spec (.of ℂ[X])
private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev grade {V : Scheme} (f : V ⟶ ProjectiveSpace.complexBase) (z : V) :=
  SupportDimension.supportTranscendenceDimension (irreducibleSetEquivPoints.symm z) f

theorem exists_totalSupport_of_principal_open_fibre_cycle_support
    {X F : CS} [IsIntegral X.left] [IsNoetherian X.left] [LocallyOfFiniteType X.hom]
    (I : X.left.IdealSheafData) [IsNoetherian I.subscheme]
    (i : F ⟶ X) [IsNoetherian (I.comap i.left).subscheme]
    {O : Scheme} (a : O ⟶ X.left) [IsOpenImmersion a]
    (v : F ⟶ Over.mk (a ≫ X.hom)) (hv : v.left ≫ a = i.left)
    (f : O ⟶ Line) [Flat f] [Flat ((I.comap a).subschemeι ≫ f)]
    (c : ℂ) (h : IsPullback v.left F.hom f (evalPoint c))
    (d : ℕ) (hd : ∀ C : irreducibleComponents (I.comap i.left).subscheme,
      grade F.hom (componentPoint F (I.comap i.left) C) ≤ d)
    (z : SchemeDimensionCyclePoint F.hom d) (hz : z ∈ (subschemeCycle F (I.comap i.left) d).support) :
    ∃ x ∈ (subschemeCycle X I (d + 1)).support, x.val ⤳ i.left z.val := by
  let Y := Over.mk (a ≫ X.hom)
  let j : Y ⟶ X := Over.homMk a rfl
  let _ : Nonempty Y.left := ⟨v.left z.val⟩
  let _ : IsIntegral Y.left := isIntegral_of_isOpenImmersion a
  let _ : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion a)
  let _ : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian a
  let _ : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace a
  let _ : IsNoetherian Y.left := ⟨⟩
  let _ : IsNoetherian O := inferInstanceAs (IsNoetherian Y.left)
  let _ : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (a ≫ X.hom))
  let A := I.comap a
  let _ : IsLocallyNoetherian A.subscheme := LocallyOfFiniteType.isLocallyNoetherian A.subschemeι
  let _ : CompactSpace A.subscheme := QuasiCompact.compactSpace_of_compactSpace A.subschemeι
  let _ : IsNoetherian A.subscheme := ⟨⟩
  let _ : IsClosedImmersion (evalPoint c) := evalPoint_isClosedImmersion c
  let _ : IsClosedImmersion v.left := MorphismProperty.of_isPullback h.flip inferInstance
  have hI : A.comap v.left = I.comap i.left := by
    change (I.comap a).comap v.left = _
    rw [← Scheme.IdealSheafData.comap_comp, hv]
  let _ : IsNoetherian (A.comap v.left).subscheme := hI.symm ▸
    inferInstanceAs (IsNoetherian (I.comap i.left).subscheme)
  have hd' : ∀ C : irreducibleComponents (A.comap v.left).subscheme,
      grade F.hom (componentPoint F (A.comap v.left) C) ≤ d := hI.symm ▸ hd
  have he : subschemeCycle F (A.comap v.left) d = subschemeCycle F (I.comap i.left) d := by congr 1
  have hz' : z ∈ (subschemeCycle F (A.comap v.left) d).support := he.symm ▸ hz
  obtain ⟨x,hx,hxZ⟩ := exists_totalSupport_of_principal_fibre_cycle_support (X := Y) A f v h d hd' z hz'
  let e := openOverDimensionPointEmbedding j (d + 1)
  have hC := subschemeCycle_openRestriction X I a (d + 1)
  have hCoef := congrArg (fun q => q x) hC
  change subschemeCycle X I (d + 1) (e x) = subschemeCycle Y A (d + 1) x at hCoef
  have hMem := Finsupp.mem_support_iff.mpr (hCoef.trans_ne (Finsupp.mem_support_iff.mp hx))
  refine ⟨e x,hMem,?_⟩
  have hMap := hxZ.map a.continuous
  change (e x).val ⤳ (v.left ≫ a) z.val at hMap
  rwa [hv] at hMap

#print axioms exists_totalSupport_of_principal_open_fibre_cycle_support

end
end MumfordUpstream.PolynomialFlatFibreFundamentalCycle
