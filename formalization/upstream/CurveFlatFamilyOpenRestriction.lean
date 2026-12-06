import MumfordUpstream.CurveFlatFamilyFundamentalCycle
import MumfordUpstream.OpenImmersionComponentPoints
import MumfordUpstream.ClosedStalkComponentLength
import OAI.AlgebraicGeometry.Divisors.LineBundles.Open.CycleRestriction

/-! The dimension-graded fundamental cycle of a closed subscheme
commutes with restriction to an algebraic open. The multiplicities
are taken in the original possibly nonreduced local rings. -/

namespace MumfordUpstream.CurveFlatFamilyFundamentalCycle

open AlgebraicGeometry CategoryTheory Limits Order Set TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Open.CycleRestriction.BundleCycles
open MumfordUpstream.OpenImmersionComponentPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev CS := Over ProjectiveSpace.complexBase

private theorem componentPoint_injective (X : CS) (I : X.left.IdealSheafData) :
    Function.Injective (componentPoint X I) :=
  I.subschemeι.isEmbedding.injective.comp (componentGenericPoint_injective I.subscheme)

private theorem subschemeCycle_eq_multiplicity_at
    (X : CS) (I : X.left.IdealSheafData) [IsNoetherian I.subscheme] (d : ℕ)
    (x : SchemeDimensionCyclePoint X.hom d) (C : irreducibleComponents I.subscheme)
    (hx : componentPoint X I C = x.val) :
    subschemeCycle X I d x = componentMultiplicity X I C := by
  classical
  let _ := (NoetherianSpace.finite_irreducibleComponents (α := I.subscheme)).fintype
  rw [subschemeCycle_apply, Finset.sum_eq_single C]
  · rw [ite_eq_left hx]
  · intro D _ hDC
    exact ite_eq_right (fun h => hDC (componentPoint_injective X I (h.trans hx.symm)))
  · exact fun h => (h (Finset.mem_univ C)).elim

private theorem subschemeCycle_eq_zero_off_components
    (X : CS) (I : X.left.IdealSheafData) [IsNoetherian I.subscheme] (d : ℕ)
    (x : SchemeDimensionCyclePoint X.hom d) (h : x.val ∉ range (componentPoint X I)) :
    subschemeCycle X I d x = 0 := by
  classical
  rw [subschemeCycle_apply]
  exact Finset.sum_eq_zero (fun C _ => ite_eq_right (fun hc => h ⟨C,hc⟩))

/-- The generic local ring and hence the coefficient of each retained
component are preserved by open restriction. -/
theorem subschemeCycle_openRestriction (X : CS) (I : X.left.IdealSheafData)
    [IsNoetherian I.subscheme] {O : Scheme.{0}} [IsNoetherian O] (j : O ⟶ X.left)
    [IsOpenImmersion j] [IsNoetherian (I.comap j).subscheme] (d : ℕ) :
    openDimensionCycleRestriction j X.hom d (subschemeCycle X I d) =
      subschemeCycle (Over.mk (j ≫ X.hom)) (I.comap j) d := by
  classical
  let W := Over.mk (j ≫ X.hom)
  let J := I.comap j
  let k : J.subscheme ⟶ I.subscheme := (I.comapIso j).hom ≫ pullback.snd j I.subschemeι
  let _ : IsOpenImmersion k := inferInstanceAs
    (IsOpenImmersion ((I.comapIso j).hom ≫ pullback.snd j I.subschemeι))
  have hComm : J.subschemeι ≫ j = k ≫ I.subschemeι := by
    rw [← I.comapIso_hom_fst j, Category.assoc, pullback.condition]
    rfl
  have hm (z : J.subscheme) : j (J.subschemeι z) = I.subschemeι (k z) :=
    congrArg (fun w : J.subscheme ⟶ X.left => w z) hComm
  have hr : range J.subschemeι = j ⁻¹' range I.subschemeι := by
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨k z,(hm z).symm⟩
    · intro hv
      have h₀ : v ∈ range (pullback.fst j I.subschemeι) :=
        (Scheme.Pullback.range_fst j I.subschemeι).symm ▸ hv
      obtain ⟨z,hz⟩ := h₀
      refine ⟨(I.comapIso j).inv z, ?_⟩
      change ((I.comapIso j).inv ≫ J.subschemeι) z = v
      rw [I.comapIso_inv_subschemeι j]
      exact hz
  ext x
  let y := openDimensionPointEmbedding j X.hom d x
  change subschemeCycle X I d y = subschemeCycle W J d x
  by_cases hx : x.val ∈ range J.subschemeι
  · obtain ⟨z,hz⟩ := hx
    have hmap : I.subschemeι (k z) = y.val := (hm z).symm.trans (congrArg j hz)
    by_cases hMax : coheight z = 0
    · obtain ⟨C,hC⟩ := (mem_componentGenericPoint_range_iff J.subscheme z).mpr hMax
      obtain ⟨D,hD⟩ := (mem_componentGenericPoint_range_iff I.subscheme (k z)).mpr
        ((coheight_zero_iff_of_openImmersion k z).mpr hMax)
      have hCX : componentPoint W J C = x.val := (congrArg J.subschemeι hC).trans hz
      have hDY : componentPoint X I D = y.val := (congrArg I.subschemeι hD).trans hmap
      rw [subschemeCycle_eq_multiplicity_at X I d y D hDY,
        subschemeCycle_eq_multiplicity_at W J d x C hCX]
      unfold componentMultiplicity
      rw [hC, hD]
      have hLen := ClosedStalkComponentLength.length_self_ringEquiv
        (asIso (k.stalkMap z)).commRingCatIsoToRingEquiv
      exact congrArg (fun n : ℕ∞ => (n.toNat : ℚ)) hLen
    · have hx' : x.val ∉ range (componentPoint W J) := by
        rintro ⟨C,hC⟩
        have h := J.subschemeι.isEmbedding.injective (hC.trans hz.symm)
        exact hMax ((mem_componentGenericPoint_range_iff J.subscheme z).mp ⟨C,h⟩)
      have hy' : y.val ∉ range (componentPoint X I) := by
        rintro ⟨D,hD⟩
        have h := I.subschemeι.isEmbedding.injective (hD.trans hmap.symm)
        exact hMax ((coheight_zero_iff_of_openImmersion k z).mp
          ((mem_componentGenericPoint_range_iff I.subscheme (k z)).mp ⟨D,h⟩))
      rw [subschemeCycle_eq_zero_off_components X I d y hy',
        subschemeCycle_eq_zero_off_components W J d x hx']
  · have hx' : x.val ∉ range (componentPoint W J) :=
      fun ⟨C,hC⟩ => hx ⟨componentGenericPoint J.subscheme C,hC⟩
    have hy' : y.val ∉ range (componentPoint X I) := by
      rintro ⟨D,hD⟩
      apply hx
      rw [hr]
      exact ⟨componentGenericPoint I.subscheme D,hD⟩
    rw [subschemeCycle_eq_zero_off_components X I d y hy',
      subschemeCycle_eq_zero_off_components W J d x hx']

#print axioms subschemeCycle_openRestriction

end

end MumfordUpstream.CurveFlatFamilyFundamentalCycle
