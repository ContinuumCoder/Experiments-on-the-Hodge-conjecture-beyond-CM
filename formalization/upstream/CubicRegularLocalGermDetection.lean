import MumfordUpstream.CubicRegularAmbientBetti
import MumfordUpstream.CubicRelativePointCoefficients
import MumfordUpstream.RelativeBettiCoefficientExtension
import MumfordUpstream.RelativeSupportPullback
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision

/-! A relative germ at a marked point can be tested on its punctured
ambient neighborhoods in the degrees of the residue calculation. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace Opposite
open CubicRegularAmbient CubicRelativePointSigns RelativeSupportPullback CubicAmbientSeparation
open RelativeBettiCoefficientExtension
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev X := ambientTop
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev O := (ambientComplement : Set X)
private abbrev S := ambientCubicSingularPoints
private abbrev A (V : Opens X) := relativeOpenSubspace O V
private abbrev B (V : Opens X) := relativeOpenSubspace (Sᶜ : Set X) V

private theorem complexRelativeMap_congr {Y : TopCat.{0}} {A' : Set Y} {f g : Y ⟶ X}
    (h : f = g) (hf : MapsTo f A' O) (hg : MapsTo g A' O) (n : ℕ) :
    relativeSingularCohomologyMap C f hf n = relativeSingularCohomologyMap C g hg n := by
  subst g
  rfl

private theorem localFiniteSupport_isZero (V : Opens X) (n : ℕ) (hn : n < 10) :
    IsZero (relativeSingularCohomology C (TopCat.of V) (B V) n) := by
  let K := S ∩ (V : Set X)
  have hK : K.Finite := ambientCubicSingularPoints_finite.subset inter_subset_left
  let : T2Space X := compactAmbient_t2Space
  have hKV : K ⊆ (V : Set X) := inter_subset_right
  let e := compactSupportExcisionCohomologyIso X (V : Set X) K
    hK.isCompact V.isOpen hKV n
  have hs : V.inclusion' ⁻¹' Kᶜ = B V := by
    ext x
    change (x.val ∉ S ∩ (V : Set X)) ↔ x.val ∉ S
    have hx : x.val ∈ (V : Set X) := x.property
    simp only [mem_inter_iff,hx,and_true]
  have hz : IsZero (relativeSingularCohomology Q X Kᶜ n) :=
    ambientFiniteSupportRelative_isZero K hK n hn
  have hV : IsZero (relativeSingularCohomology Q (TopCat.of V) (B V) n) :=
    hs ▸ hz.of_iso e.symm
  let G := relativeSingularCohomology Q (TopCat.of V) (B V) n
  let : Subsingleton G := ModuleCat.subsingleton_of_isZero hV
  let : Module.Finite ℚ G := Module.Finite.of_surjective (0 : ℚ →ₗ[ℚ] G)
    (fun x => ⟨0, Subsingleton.elim _ x⟩)
  let E := MumfordUpstream.RelativeBettiCoefficientExtension.relativeCohomologyCoefficientEquiv
    ℂ (TopCat.of V) (B V) n
  exact ModuleCat.isZero_iff_subsingleton.mpr E.symm.injective.subsingleton

private abbrev k (V : Opens X) := subspaceInclusion (TopCat.of V) (B V)

private theorem localPunctureRestriction_isIso (V : Opens X) (n : ℕ) (hn : n < 9) :
    IsIso (relativeSingularCohomologyMap C (k V) (A := k V ⁻¹' (A V)) (B := A V)
      (fun _ hx => hx) n) :=
  RelativeTripleLift.relativeClass_restrict_isIso_of_support_isZero C (TopCat.of V)
    (fun _ hx => ambientComplement_le_regularOpen hx) n
    (localFiniteSupport_isZero V n (by omega)) (localFiniteSupport_isZero V (n+1) (by omega))

/-- A global relative class with zero restriction on a punctured neighborhood
has zero actual relative germ at the marked point in that neighborhood. -/
theorem compactRelativeComplexPointGerm_zero_of_punctured_neighborhood
    (i : Fin 2) (n : ℕ) (hn : n < 9) (V : Opens X) (hi : compactWitnessAmbientSingularPoint i ∈ V)
    (z : relativeSingularCohomology C X O n)
    (hz : relativeSingularCohomologyMap C (k V ≫ V.inclusion')
      (A := k V ⁻¹' (A V)) (B := O) (fun _ hx => hx) n z = 0) :
    compactRelativeComplexPointGerm i n z = 0 := by
  let P := relativeCohomologyPresheaf C X O n
  let r := relativeSingularCohomologyMap C V.inclusion' (A := A V) (B := O) (fun _ hx => hx) n
  let q := relativeSingularCohomologyMap C (k V) (A := k V ⁻¹' (A V)) (B := A V) (fun _ hx => hx) n
  let : IsIso q := localPunctureRestriction_isIso V n hn
  have hq : q (r z) = 0 := by
    have h := relativeSingularCohomologyMap_comp C (k V) V.inclusion'
      (A := k V ⁻¹' (A V)) (B := A V) (C := O) (fun _ hx => hx) (fun _ hx => hx) n
    exact (ConcreteCategory.congr_hom h z).trans hz
  have hQ : q (r z) = q 0 := hq.trans (map_zero q.hom).symm
  have h0 : r z = 0 := (ConcreteCategory.bijective_of_isIso q).injective hQ
  let e := relativeCohomologyPresheafTopIso C X O n
  let b : V ⟶ (⊤ : Opens X) := homOfLE le_top
  let f := (Opens.toTopCat X).map b
  let g := (Opens.inclusionTopIso X).hom
  have hfg : f ≫ g = V.inclusion' := by apply TopCat.ext; intro x; rfl
  let hfg₀ : MapsTo (f ≫ g) (A V) O := fun _ hx => hx
  let hfg₁ : MapsTo V.inclusion' (A V) O := fun _ hx => hx
  have hR : relativeSingularCohomologyMap C (f ≫ g) hfg₀ n = r :=
    complexRelativeMap_congr hfg hfg₀ hfg₁ n
  have hb : e.inv ≫ P.map b.op = r := by
    change relativeSingularCohomologyMap C g (A := A ⊤) (B := O) (fun _ hx => hx) n ≫
      relativeSingularCohomologyMap C f (A := A V) (B := A ⊤) (fun _ hx => hx) n = _
    exact (relativeSingularCohomologyMap_comp C f g
      (A := A V) (B := A ⊤) (C := O) (fun _ hx => hx) (fun _ hx => hx) n).trans
      hR
  let p := compactWitnessAmbientSingularPoint i
  have h := P.germ_res_apply b p hi (e.inv z)
  change P.germ V p hi (P.map b.op (e.inv z)) = compactRelativeComplexPointGerm i n z at h
  have hr : P.map b.op (e.inv z) = 0 := (ConcreteCategory.congr_hom hb z).trans h0
  rw [hr,map_zero] at h
  exact h.symm

#print axioms compactRelativeComplexPointGerm_zero_of_punctured_neighborhood

end
end MumfordUpstream.CubicAmbientTopology
