import OAI.AlgebraicTopology.LocalHomology.CenteredComplexOrientation
import OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps

/-! Orientation transport along an actual continuous family of local
coordinate embeddings. -/

namespace MumfordUpstream.ContinuousFamilyLocalOrientation

open CategoryTheory
open TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps.Cycles
open OAI.AlgebraicTopology.LocalHomology
open OAI.AlgebraicTopology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev E (d : ℕ) := Fin d → ℂ

variable (d : ℕ) {M : Type} [TopologicalSpace M]
  (F : unitInterval × M → E d) (hF : Continuous F) (x : M)
  (hI : ∀ t, Function.Injective (fun x => F (t,x)))

private abbrev punctured : TopPair := TopPair.ofSubset (X := TopCat.of M) ({x}ᶜ : Set M)
private abbrev model := FundamentalClass.Singular.puncturedPair ℂ d

private def centeredFamilyMap (t : unitInterval) : TopCat.of M ⟶ TopCat.of (E d) :=
  TopCat.ofHom ⟨fun y => F (t,y) - F (t,x),
    (hF.comp (continuous_const.prodMk continuous_id)).sub continuous_const⟩

include hI in
private theorem centeredFamilyMap_injective (t : unitInterval) :
    Function.Injective (centeredFamilyMap d F hF x t) := by
  intro y z h
  apply hI t
  change F (t,y) - F (t,x) = F (t,z) - F (t,x) at h
  simpa only [sub_eq_add_neg,add_right_cancel_iff] using h

private theorem centeredFamilyMap_at_center (t : unitInterval) :
    centeredFamilyMap d F hF x t x = 0 := sub_self _

/-- Center each coordinate map at its moving image of the origin. -/
def centeredFamilyPair (t : unitInterval) : punctured x ⟶ model d :=
  TopPair.ofHom (centeredFamilyMap d F hF x t)
    (TopCat.ofHom ⟨fun z => ⟨F (t,z.val) - F (t,x),
      fun h => z.property (hI t (sub_eq_zero.mp h))⟩,
      ((hF.comp (continuous_const.prodMk continuous_subtype_val)).sub continuous_const).subtype_mk _⟩)
    (by ext _; rfl)

private def centeredFamilyHomotopy :
    TopPair.Homotopy (centeredFamilyPair d F hF x hI 0) (centeredFamilyPair d F hF x hI 1) where
  fst :=
    { toFun := fun tx : unitInterval × M => F tx - F (tx.1,x)
      continuous_toFun := hF.sub (hF.comp (continuous_fst.prodMk continuous_const))
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  snd :=
    { toFun := fun tx => ⟨F (tx.1,tx.2.val) - F (tx.1,x),
        fun h => tx.2.property (hI tx.1 (sub_eq_zero.mp h))⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact (hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).sub
          (hF.comp (continuous_fst.prodMk continuous_const))
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  w := rfl

/-- The maps of punctured pairs at the two ends act identically on local
homology. In particular the canonical local generator has the same image. -/
theorem centeredFamily_relativeHomologyMap_eq (n : ℕ) :
    CohomologyTo.relativeHomologyMap ℤ n (centeredFamilyPair d F hF x hI 1) =
      CohomologyTo.relativeHomologyMap ℤ n (centeredFamilyPair d F hF x hI 0) :=
  ((RelativeHomotopyInvariance.TopPair.Homotopy.congr_relativeHomologyMap
    (centeredFamilyHomotopy d F hF x hI)) n).symm

/-- The corresponding equality on actual pointed local homology. -/
theorem centeredFamily_injectiveLocalHomologyMapTo_eq (n : ℕ) :
    injectiveLocalHomologyMapTo (centeredFamilyMap d F hF x 1)
      (centeredFamilyMap_injective d F hF x hI 1) x 0 (centeredFamilyMap_at_center d F hF x 1) n =
    injectiveLocalHomologyMapTo (centeredFamilyMap d F hF x 0)
      (centeredFamilyMap_injective d F hF x hI 0) x 0 (centeredFamilyMap_at_center d F hF x 0) n := by
  exact ModuleCat.hom_ext (centeredFamily_relativeHomologyMap_eq d F hF x hI n)

/-- A centered chart transition isotopic to the inclusion of an open
coordinate neighborhood fixes the actual integral local homology. -/
theorem localHomologyIsoTo_eq_id_of_centered_family
    (e : OpenPartialHomeomorph (E d) (E d)) (U : Opens (E d))
    (hU : (U : Set (E d)) ⊆ e.source) (h₀ : 0 ∈ U) (he₀ : e 0 = 0)
    (F : unitInterval × U → E d) (hF : Continuous F)
    (hI : ∀ t, Function.Injective (fun z => F (t,z)))
    (hStart : ∀ z : U, F (0,z) - F (0,⟨0,h₀⟩) = z.val)
    (hEnd : ∀ z : U, F (1,z) - F (1,⟨0,h₀⟩) = e z.val) (n : ℕ) :
    (openPartialLocalHomologyIsoTo (X := TopCat.of (E d)) (Y := TopCat.of (E d))
      e 0 0 (hU h₀) he₀ n).hom = 𝟙 _ := by
  let E₀ := TopCat.of (E d)
  let V := (U : Set (E d))
  let z₀ : U := ⟨0,h₀⟩
  let I := OAI.AlgebraicGeometry.CycleClass.Geometric.LocalExcision.Cycles.localExcisionHomologyIso
    E₀ V 0 h₀ U.isOpen n
  let v := openPartialRestrictionMap (X := E₀) (Y := E₀) e V hU
  have hv : v z₀ = 0 := he₀
  have h1 : centeredFamilyMap d F hF z₀ 1 = v := TopCat.hom_ext (ContinuousMap.ext hEnd)
  have h0 : centeredFamilyMap d F hF z₀ 0 =
      OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceInclusion E₀ V :=
    TopCat.hom_ext (ContinuousMap.ext hStart)
  have hI₀ := centeredFamily_injectiveLocalHomologyMapTo_eq d F hF z₀ hI n
  have hR := openPartialLocalHomologyIsoTo_restriction
    (X := E₀) (Y := E₀) e V hU 0 0 h₀ he₀ n
  have h1' :
      injectiveLocalHomologyMapTo (centeredFamilyMap d F hF z₀ 1)
        (centeredFamilyMap_injective d F hF z₀ hI 1) z₀ 0
        (centeredFamilyMap_at_center d F hF z₀ 1) n =
      injectiveLocalHomologyMapTo v
        (openPartialRestrictionMap_injective (X := E₀) (Y := E₀) e V hU) z₀ 0 hv n :=
    relativeSingularHomologyMap_congr h1 _ _ n
  have h0' :
      injectiveLocalHomologyMapTo (centeredFamilyMap d F hF z₀ 0)
        (centeredFamilyMap_injective d F hF z₀ hI 0) z₀ 0
        (centeredFamilyMap_at_center d F hF z₀ 0) n =
      injectiveLocalHomologyMap
        (OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceInclusion E₀ V)
        Subtype.val_injective z₀ n :=
    relativeSingularHomologyMap_congr h0 _ _ n
  apply (cancel_epi I.hom).mp
  rw [Category.comp_id]
  change HomologicalComplex.homologyMap _ n ≫ _ = HomologicalComplex.homologyMap _ n
  rw [hR,← h1',hI₀,h0',localExcisionHomologyMap_eq_injective]

#print axioms centeredFamily_relativeHomologyMap_eq
#print axioms centeredFamily_injectiveLocalHomologyMapTo_eq
#print axioms localHomologyIsoTo_eq_id_of_centered_family

end
end MumfordUpstream.ContinuousFamilyLocalOrientation
