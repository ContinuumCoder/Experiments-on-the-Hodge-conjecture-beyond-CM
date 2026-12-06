import MumfordUpstream.CartierResidueOpenAffineComparison
import MumfordUpstream.ClosedOpenModuleDirectImage

/-! Compatibility of the actual residue sheaf morphism with open
restriction where the auxiliary divisor is absent. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7400000
set_option maxRecDepth 18000

attribute [local instance] OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.sectionAlgebra

private abbrev Inv {X E : Scheme.{0}} (c : E ⟶ X) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)

variable {X Y : Over complexBase} (f : X ⟶ Y) [IsOpenImmersion f.left] [Smooth X.hom]
  {C D : Scheme.{0}} (i : C ⟶ Y.left) (j : D ⟶ X.left) [IsClosedImmersion i] [IsClosedImmersion j]
  (u : D ⟶ C) [IsOpenImmersion u] (h : j ≫ f.left = u ≫ i)
  (E : Y.left.IdealSheafData)

private abbrev F : X.left.IdealSheafData := ⊤
private abbrev V (U : X.left.affineOpens) : Y.left.affineOpens :=
  ⟨f.left ''ᵁ U.1,U.2.image_of_isOpenImmersion f.left⟩
private abbrev D₀ : Over complexBase := Over.mk (j ≫ X.hom)
private abbrev v := closedAffineOpenMap f i j u h
local instance residueSheafSquareOpen : IsOpenImmersion (v f i j u h).left :=
  inferInstanceAs (IsOpenImmersion u)

variable (hI : Inv (E.comap i).subschemeι) (hJ : Inv ((F (X := X)).comap j).subschemeι)
  (hE : Inv (i.ker * E).subschemeι) (hF : Inv (j.ker * (F (X := X))).subschemeι)
  (hEF : j.ker * (F (X := X)) = (i.ker * E).comap f.left)
  (hG : j.ker = i.ker.comap f.left)
  (hB : Opens.IsBasis (Set.range (fun W : CartierLogOpenAffineChart
    (C := i.ker * E) (D := j.ker * (F (X := X))) f => W.key.1)))
  (hOld : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
  (hNew : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := X) (i := j) (E := F (X := X)))))
  (h₂ : ∀ x : (E.comap i).subscheme, (E.comap i).subschemeι x ∉ u.opensRange)

private abbrev R := Scheme.Modules.restrictFunctor f.left
private abbrev P {A B : Scheme.{0}} (a : A ⟶ B) := Scheme.Modules.pushforward a
private abbrev R₀ (q : ℕ) := regularToCartierLogModule (D₀ j) ((F (X := X)).comap j).subschemeι q hJ
private abbrev Q (q : ℕ) := cartierLogAlgebraicComplementMap (v f i j u h)
  (E.comap i).subschemeι q hI h₂

def cartierResidueOpenRegularTarget (q : ℕ) :=
  closedOpenModuleDirectImage f i j u h (Q f i j u h E hI h₂ q ≫ (P u).map (R₀ j hJ q))

structure CommonResidueChart where
  U : X.left.affineOpens
  ι : Type
  finiteIndex : Fintype ι
  orderedIndex : LinearOrder ι
  c : @AffineCrossingData Γ(Y.left,(V f U).1) ι _ (sectionAlgebra Y (op (V f U).1)) finiteIndex
  hg : i.ker.ideal (V f U) = Ideal.span {@AffineCrossingData.g _ _ _ _ finiteIndex c}
  ht : E.ideal (V f U) = Ideal.span {@AffineCrossingData.t _ _ _ _ finiteIndex c}
  unit : IsUnit (@AffineCrossingData.t _ _ _ _ finiteIndex c)

private abbrev Witness := CommonResidueChart f i E
private abbrev Chart := Witness f i E ⊕ {U : X.left.affineOpens // j ⁻¹ᵁ U.1 = ⊥}
private abbrev atOpen : Chart f i j E → X.left.Opens
  | .inl U => U.U.1
  | .inr U => U.val.1

variable (q : ℕ) (hCharts : ∀ (W : X.left.Opens) (x : D), j x ∈ W →
    ∃ U : Witness f i E, j x ∈ U.U.1 ∧ U.U.1 ≤ W)

include hCharts in
private theorem comparisonBasis : Opens.IsBasis (Set.range (atOpen f i j E)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hx
  by_cases ht : x ∈ Set.range j
  · obtain ⟨y,rfl⟩ := ht
    obtain ⟨U,hy,hU⟩ := hCharts W y hx
    exact ⟨U.U.1,⟨Sum.inl U,rfl⟩,hy,hU⟩
  · let Z : X.left.Opens := ⟨(Set.range j)ᶜ,j.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    obtain ⟨U,hU,hxU,hV⟩ := exists_isAffineOpen_mem_and_subset
      (U := W ⊓ Z) (show x ∈ W ⊓ Z from ⟨hx,ht⟩)
    have hEmpty : j ⁻¹ᵁ U = ⊥ := by
      apply le_antisymm _ bot_le
      intro y hy
      have hz := (hV hy).2
      exact (hz (Set.mem_range_self y)).elim
    exact ⟨U,⟨Sum.inr ⟨⟨U,hU⟩,hEmpty⟩,rfl⟩,hxU,hV.trans inf_le_left⟩

include hEF hG hCharts in
theorem cartierResidueOpen_sheaf :
    (cartierLogNormalizedOpenRestrictionIso f hE hF hB (q+1)).hom ≫
      cartierResidueSheafMap hF hJ q hNew =
    (R f).map (cartierResidueSheafMap hE hI q hOld) ≫
      cartierResidueOpenRegularTarget f i j u h E hI hJ h₂ q := by
  apply ModuleSheafBasisGluing.hom_ext (atOpen f i j E) (comparisonBasis f i j E hCharts) _ _
  intro U x
  cases U with
  | inr W =>
      let J := cartierLogModule (D₀ j) ((F (X := X)).comap j).subschemeι q hJ
      let := closedPushforward_sections_subsingleton j J W.val.1 W.property
      exact Subsingleton.elim _ _
  | inl W =>
      letI : Fintype W.ι := W.finiteIndex
      letI : LinearOrder W.ι := W.orderedIndex
      let U₀ := W.U
      let c := W.c
      let d := residueChartOnRegularOpen f U₀ c
      obtain ⟨s,hs⟩ := W.unit
      have hNat := principalIdeal_openImage f U₀ i.ker c.g W.hg
      rw [← hG] at hNat
      have hg' : j.ker.ideal U₀ = Ideal.span {d.g} := hNat
      have ht' : (F (X := X)).ideal U₀ = Ideal.span {d.t} := by
        rw [Scheme.IdealSheafData.ideal_top,residueChartOnRegularOpen_boundary,
          Ideal.span_singleton_one]
        rfl
      have ha := cartierResidueOpen_affine f i j u h E (F (X := X)) U₀ c W.hg W.ht hg' ht'
        hI hJ hE hF hEF hB hOld hNew h₂ q s hs.symm x
      let ρ := (cartierResidueSheafMap hE hI q hOld).val.app (op (V f U₀).1)
      let R' := R₀ j hJ q
      let m := Q f i j u h E hI h₂ q ≫ (P u).map R'
      let k := closedOpenModuleDirectImage f i j u h m
      let r := (homOfLE (closedOpenPreimage_le f i j u h U₀.1)).op
      let y := (Q f i j u h E hI h₂ q).val.app (op (i ⁻¹ᵁ (V f U₀).1)) (ρ x)
      have hr := closedOpenModuleDirectImage_app f i j u h m U₀.1 (ρ x)
      change k.val.app (op U₀.1) (ρ x) = _ at hr
      have hComm := ConcreteCategory.congr_hom (R'.val.naturality r) y
      exact ha.trans (hComm.trans hr.symm)

#print axioms cartierResidueOpen_sheaf

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
