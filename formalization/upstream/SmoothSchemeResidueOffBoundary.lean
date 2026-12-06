import MumfordUpstream.SmoothAffineCrossingDescent
import MumfordUpstream.AffineSmoothResidueChart
import MumfordUpstream.ClosedSubschemeOffOpen

/-! On the open complement of the exceptional divisor, a smooth Cartier
divisor has an ordinary logarithmic residue chart. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Limits Opposite KaehlerDifferential Module
open CubicAlgebraicDivisorOverlap Mumford.Cubic AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

private abbrev quotientIdeal {R : CommRingCat.{0}} (g : R) : (Spec R).IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))).ker

theorem exists_smoothZariskiResidue_offBoundary_within (Y : Over complexBase) [Smooth Y.hom]
    {Z : Scheme.{0}} (i : Z ⟶ Y.left) [IsClosedImmersion i] [Smooth (i ≫ Y.hom)]
    (E : Y.left.IdealSheafData) (x : Z) (hxE : i x ∉ E.support)
    (V : Y.left.affineOpens) (hxV : i x ∈ V.1) (g : Γ(Y.left,V.1)) (hg : IsRegular g)
    (hI : i.ker.ideal V = Ideal.span {g}) :
    ∃ (A : CommRingCat.{0}) (_ : Algebra ℂ A) (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι)
      (z : AffineCrossingData A ι) (j : Spec A ⟶ Y.left),
      IsOpenImmersion j ∧ i x ∈ Set.range j ∧ Set.range j ⊆ V.1 ∧
      j ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ∧
      i.ker.comap j = quotientIdeal z.g ∧ E.comap j = quotientIdeal z.t ∧
      z.t = 1 ∧ ∀ n, (z.logResidueShortComplex n).ShortExact := by
  classical
  let O : Y.left.Opens := ⟨(E.support : Set Y.left)ᶜ,E.support.isClosed.isOpen_compl⟩
  obtain ⟨U,hU,hxU,hUa,hFree⟩ := SmoothAffineFormBasis.exists_affineFree_differentials_within
    Y (V.1 ⊓ O) (i x) ⟨hxV,hxE⟩
  let Uₐ : Y.left.affineOpens := ⟨U,hUa⟩
  let R := Γ(Y.left,U)
  let j := hUa.fromSpec
  let ρ := Y.left.presheaf.map (homOfLE (hU.trans inf_le_left)).op
  let g' := ρ g
  have hIU : i.ker.ideal Uₐ = Ideal.span {g'} := by
    rw [← i.ker.map_ideal (U := Uₐ) (V := V) (hU.trans inf_le_left),hI,Ideal.map_span,Set.image_singleton]
    rfl
  have hR : ρ.hom.Flat := by
    have hmap := HasRingHomProperty.appLE (P := @Flat) (f := 𝟙 Y.left) (by infer_instance) V Uₐ
      (show U ≤ (𝟙 Y.left) ⁻¹ᵁ V.1 by simpa only [Scheme.Hom.id_preimage] using hU.trans inf_le_left)
    convert hmap using 1
    simp [Scheme.Hom.appLE,ρ]
  have hg' : IsRegular g' := by
    let : Algebra Γ(Y.left,V.1) R := ρ.hom.toAlgebra
    let : Module.Flat Γ(Y.left,V.1) R := RingHom.flat_algebraMap_iff.mp hR
    exact Mumford.isRegular_algebraMap_of_flat hg
  have hIJ : i.ker.comap j = quotientIdeal g' := by
    rw [ideal_comap_fromSpec_eq_affineQuotient Uₐ i.ker, hIU]
  have hEU : E.ideal Uₐ = ⊤ := by
    apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
    rw [← affineQuotientIdeal_support, ← ideal_comap_fromSpec_eq_affineQuotient Uₐ E,
      Scheme.IdealSheafData.support_comap]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hp₀ : j p ∈ Set.range j := Set.mem_range_self p
    rw [hUa.range_fromSpec] at hp₀
    have hMem : j p ∈ U := hp₀
    exact (hU.trans inf_le_right hMem) hp
  have hEJ : E.comap j = quotientIdeal (1 : R) := by
    rw [ideal_comap_fromSpec_eq_affineQuotient Uₐ E, hEU, ← Ideal.span_singleton_one]
  obtain ⟨q,hq⟩ : i x ∈ Set.range j := hUa.range_fromSpec.symm ▸ hxU
  have hqg : g' ∈ q.asIdeal := by
    have hSup : q ∈ (i.ker.comap j).support := by
      rw [Scheme.IdealSheafData.support_comap]
      change j q ∈ (i.ker.support : Set _)
      rw [hq,Scheme.Hom.support_ker]
      exact subset_closure (Set.mem_range_self x)
    rw [hIJ] at hSup
    change q ∈ ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g'})))).ker.support : Set (Spec R)) at hSup
    rw [affineQuotientIdeal_support] at hSup
    exact hSup (Ideal.mem_span_singleton_self g')
  let B := hypersurfaceRing g'
  let v := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g'})))
  let : IsClosedImmersion v := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hK : v.ker = (pullback.fst j i).ker := hIJ.symm.trans
    (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i j).symm
  let e := closedImmersionsIso_of_sameKernel v (pullback.fst j i) hK
  let r := e.hom ≫ pullback.snd j i
  have hr : v ≫ j = r ≫ i := by
    rw [← closedImmersionsIso_of_sameKernel_hom_inclusion v (pullback.fst j i) hK,
      Category.assoc,pullback.condition,← Category.assoc]
  let : Smooth (r ≫ i ≫ Y.hom) := inferInstance
  have hj := affineFromSpec_complexStructure Y hUa
  have hB : v ≫ j ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
    rw [hj, ← Spec.map_comp]
    rfl
  let : Algebra.Smooth ℂ B := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)
      (φ := CommRingCat.ofHom (algebraMap ℂ B))).mp (hB ▸ by
        rw [← Category.assoc,hr,Category.assoc]
        infer_instance))
  let : Algebra.Smooth ℂ R := affineFromSpec_ringSmooth Y hUa
  let : Module.Free R Ω[R⁄ℂ] := hFree
  let ι := Module.Free.ChooseBasisIndex R Ω[R⁄ℂ]
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨d,hd,z,hzG,hzT,hSES⟩ := AffineCrossingData.exists_withoutBoundary_at_smoothPoint
    (Module.Free.chooseBasis R Ω[R⁄ℂ]) g' hg' q hqg
  let A := CommRingCat.of (Localization.Away d)
  let l := CommRingCat.ofHom (algebraMap R A)
  let k := Spec.map l ≫ j
  have hqD : q ∈ (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum R)) := hd
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away d) d] at hqD
  obtain ⟨q',hq'⟩ := hqD
  have hxk : i x ∈ Set.range k := ⟨q', (congrArg j hq').trans hq⟩
  have hk : k ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    dsimp only [k]
    rw [Category.assoc,hj,← Spec.map_comp]
    congr 1
  have hIK : i.ker.comap k = quotientIdeal z.g := by
    rw [Scheme.IdealSheafData.comap_comp,hIJ,hzG]
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g'})))).ker.comap
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) = _
    rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap,Ideal.map_span,Set.image_singleton]
  have hEK : E.comap k = quotientIdeal z.t := by
    rw [Scheme.IdealSheafData.comap_comp,hEJ,hzT]
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(1:R)})))).ker.comap
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) = _
    rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap,Ideal.map_span,Set.image_singleton,map_one]
  have hRange : Set.range k ⊆ V.1 := by
    rintro _ ⟨s,rfl⟩
    apply hU.trans inf_le_left
    have hs : j (Spec.map l s) ∈ Set.range j := Set.mem_range_self _
    rwa [hUa.range_fromSpec] at hs
  exact ⟨A,inferInstance,ι,inferInstance,inferInstance,z,k,inferInstance,hxk,hRange,hk,hIK,hEK,hzT,hSES⟩

theorem exists_smoothZariskiResidue_offBoundary (Y : Over complexBase) [Smooth Y.hom]
    {Z : Scheme.{0}} (i : Z ⟶ Y.left) [IsClosedImmersion i] [Smooth (i ≫ Y.hom)]
    (E : Y.left.IdealSheafData) (x : Z) (hxE : i x ∉ E.support)
    (V : Y.left.affineOpens) (hxV : i x ∈ V.1) (g : Γ(Y.left,V.1)) (hg : IsRegular g)
    (hI : i.ker.ideal V = Ideal.span {g}) :
    ∃ (A : CommRingCat.{0}) (_ : Algebra ℂ A) (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι)
      (z : AffineCrossingData A ι) (j : Spec A ⟶ Y.left),
      IsOpenImmersion j ∧ i x ∈ Set.range j ∧
      j ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ∧
      i.ker.comap j = quotientIdeal z.g ∧ E.comap j = quotientIdeal z.t ∧
      z.t = 1 ∧ ∀ n, (z.logResidueShortComplex n).ShortExact := by
  obtain ⟨A,a,ι,fi,li,z,j,hj,hx,_,hjC,hjG,hjT,ht,hS⟩ :=
    exists_smoothZariskiResidue_offBoundary_within Y i E x hxE V hxV g hg hI
  exact ⟨A,a,ι,fi,li,z,j,hj,hx,hjC,hjG,hjT,ht,hS⟩

#print axioms exists_smoothZariskiResidue_offBoundary_within
#print axioms exists_smoothZariskiResidue_offBoundary

end
end MumfordUpstream
