import MumfordUpstream.CubicSupportSignArrow
import MumfordUpstream.CubicSupportPointKernel

/-! # The deck comparison on the native lower support truncation -/

namespace MumfordUpstream.CubicSupportSignKernel

open CategoryTheory CategoryTheory.Pretriangulated TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicSupportSignArrow

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev X := ambientTop
private abbrev Q := ModuleCat.{0} ℚ
local instance sheafDerived (Y : TopCat.{0}) : HasDerivedCategory (RationalSheaves Y) := HasDerivedCategory.standard _
local instance moduleDerived : HasDerivedCategory Q := HasDerivedCategory.standard _

private abbrev j := ambientComplementInclusion
private abbrev hj := ambientComplementInclusion_isOpenEmbedding
private abbrev e : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev F := derivedRationalPushforward e.hom
private abbrev h := rationalHypercohomology X 6
private abbrev t := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
private abbrev l := t.truncLE 5
private abbrev C := rationalSupportSheafComplex j
private abbrev L := rationalSupportTruncation j 6
private abbrev ι : L ⟶ C := (t.truncLEι 5).app C

/-- The first vertex of the localization-triangle lift of the actual deck square. -/
def compactSupportDeckSheafIso : F.obj C ≅ C :=
  ((Triangle.π₁).mapIso compactCubicSupportSignTriangleIso).symm

/-- Its lower truncation, transported by the exact deck direct image. -/
def compactSupportDeckTruncSheafIso : F.obj L ≅ L :=
  derivedRationalPushforwardTruncLEIso e C 5 ≪≫ l.mapIso compactSupportDeckSheafIso

private theorem deckTruncationSheaf_square :
    compactSupportDeckTruncSheafIso.hom ≫ ι = F.map ι ≫ compactSupportDeckSheafIso.hom := by
  let a := (derivedRationalPushforwardTruncLEIso e C 5).hom
  let b := compactSupportDeckSheafIso.hom
  let c := (t.truncLEι 5).app (F.obj C)
  have he : a ≫ c = F.map ι := derivedRationalPushforwardTruncLEIso_hom_comp_ι e C 5
  have hn : l.map b ≫ ι = c ≫ b := (t.truncLEι 5).naturality b
  change (a ≫ l.map b) ≫ ι = F.map ι ≫ b
  calc
    _ = a ≫ (l.map b ≫ ι) := Category.assoc _ _ _
    _ = a ≫ c ≫ b := congrArg (a ≫ ·) hn
    _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) he)

private abbrev Γ := derivedRationalGlobalSections X
private abbrev ρ := derivedRationalGlobalSectionsPushforwardIso e
private abbrev H := DerivedCategory.Plus.homologyFunctor Q 6

private def globalizeDeckIso (K : DerivedCategory.Plus (RationalSheaves X)) (s : F.obj K ≅ K) :
    h.obj K ≅ h.obj K := H.mapIso ((ρ.app K).symm ≪≫ Γ.mapIso s)

/-- The support cohomology comparison induced by the lift of the geometric deck square. -/
def compactSupportDeckCohomologyIso : witnessCohomologyWithSupport 6 ≅ witnessCohomologyWithSupport 6 :=
  (witnessSupportHypercohomologyIso 6).symm ≪≫ globalizeDeckIso C compactSupportDeckSheafIso ≪≫
    witnessSupportHypercohomologyIso 6

/-- The comparison induced by the same lift on the lower support truncation. -/
def compactSupportDeckTruncCohomologyIso : h.obj L ≅ h.obj L :=
  globalizeDeckIso L compactSupportDeckTruncSheafIso

/-- The lift of the deck comparison preserves the lower truncation image
inside the actual ambient degree-six support group. -/
theorem compactSupportDeckTruncation_square :
    (supportTruncationInclusion j hj 6) ≫ compactSupportDeckCohomologyIso.hom =
      compactSupportDeckTruncCohomologyIso.hom ≫ (supportTruncationInclusion j hj 6) := by
  let a := (witnessSupportHypercohomologyIso 6)
  let f := compactSupportDeckSheafIso.hom
  let g := compactSupportDeckTruncSheafIso.hom
  let p := ρ.inv.app C
  let q := ρ.inv.app L
  have hn : Γ.map ι ≫ p = q ≫ Γ.map (F.map ι) := ρ.inv.naturality ι
  have hf : Γ.map (F.map ι) ≫ Γ.map f = Γ.map g ≫ Γ.map ι := by
    rw [← Γ.map_comp, ← Γ.map_comp]
    exact congrArg Γ.map deckTruncationSheaf_square.symm
  have hs : Γ.map ι ≫ (p ≫ Γ.map f) = (q ≫ Γ.map g) ≫ Γ.map ι := by
    rw [← Category.assoc, hn, Category.assoc, hf, Category.assoc]
  have hH : h.map ι ≫ (globalizeDeckIso C compactSupportDeckSheafIso).hom =
      (globalizeDeckIso L compactSupportDeckTruncSheafIso).hom ≫ h.map ι := by
    change H.map (Γ.map ι) ≫ H.map (p ≫ Γ.map f) = H.map (q ≫ Γ.map g) ≫ H.map (Γ.map ι)
    exact (H.map_comp _ _).symm.trans ((congrArg H.map hs).trans (H.map_comp _ _))
  change (h.map ι ≫ a.hom) ≫ (a.inv ≫ (globalizeDeckIso C compactSupportDeckSheafIso).hom ≫ a.hom) =
    (globalizeDeckIso L compactSupportDeckTruncSheafIso).hom ≫ (h.map ι ≫ a.hom)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hH]

/-- In particular, the lifted comparison preserves the kernel of the two
actual ambient point restrictions. -/
theorem compactSupportDeck_preserves_pointKernel {v : witnessCohomologyWithSupport 6}
    (hv : v ∈ compactWitnessSupportToAmbientPoints.ker) :
    compactSupportDeckCohomologyIso.hom v ∈ compactWitnessSupportToAmbientPoints.ker := by
  let f := supportTruncationInclusion j hj 6
  have hr : f.hom.range = compactWitnessSupportToAmbientPoints.ker :=
    supportTruncationInclusion_range_eq_pointKernel j hj 6 (by decide)
      compactWitnessAmbientSingularPoint compactAmbientH5Point_isZero_off_singularPoints
  rw [← hr] at hv ⊢
  obtain ⟨x, rfl⟩ := hv
  exact ⟨compactSupportDeckTruncCohomologyIso.hom x, (ConcreteCategory.congr_hom compactSupportDeckTruncation_square x).symm⟩

#print axioms compactSupportDeckTruncation_square
#print axioms compactSupportDeck_preserves_pointKernel

end

end MumfordUpstream.CubicSupportSignKernel
