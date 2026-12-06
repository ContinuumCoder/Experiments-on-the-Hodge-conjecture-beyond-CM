import MumfordUpstream.CartierResidueOpenNumeratorComparison
import MumfordUpstream.CartierResidueOpenSectionSquare
import MumfordUpstream.CartierResidueSheafSequence

/-! On each common affine chart the global Cartier residue morphisms
are compatible with restriction to the regular divisor. -/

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
set_option maxHeartbeats 6100000
set_option maxRecDepth 18000

attribute [local instance] OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.sectionAlgebra

private abbrev Inv {X E : Scheme.{0}} (c : E ⟶ X) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)

variable {X Y : Over complexBase} (f : X ⟶ Y) [IsOpenImmersion f.left] [Smooth X.hom]
  {C D : Scheme.{0}} (i : C ⟶ Y.left) (j : D ⟶ X.left) [IsClosedImmersion i] [IsClosedImmersion j]
  (u : D ⟶ C) [IsOpenImmersion u] (h : j ≫ f.left = u ≫ i)
  (E : Y.left.IdealSheafData) (F : X.left.IdealSheafData) (U : X.left.affineOpens)

private abbrev V : Y.left.affineOpens := ⟨f.left ''ᵁ U.1,U.2.image_of_isOpenImmersion f.left⟩
private abbrev A := Γ(Y.left,(V f U).1)
private abbrev C₀ : Over complexBase := Over.mk (i ≫ Y.hom)
private abbrev D₀ : Over complexBase := Over.mk (j ≫ X.hom)
private abbrev v := closedAffineOpenMap f i j u h
local instance affineResidueSquareOpen : IsOpenImmersion (v f i j u h).left :=
  inferInstanceAs (IsOpenImmersion u)

variable {ι : Type} [Fintype ι] [LinearOrder ι]
  (c : AffineCrossingData (A f U) ι)
  (hg : i.ker.ideal (V f U) = Ideal.span {c.g})
  (ht : E.ideal (V f U) = Ideal.span {c.t})

private def a : CartierCrossingSectionChart Y i E :=
  ⟨V f U,ι,inferInstance,inferInstance,c,hg,ht⟩

private abbrev d := residueChartOnRegularOpen f U c

variable (hg' : j.ker.ideal U = Ideal.span {(d f U c).g}) (ht' : F.ideal U = Ideal.span {(d f U c).t})

private def b : CartierCrossingSectionChart X j F :=
  ⟨U,ι,inferInstance,inferInstance,d f U c,hg',ht'⟩

variable (hI : Inv (E.comap i).subschemeι) (hJ : Inv (F.comap j).subschemeι)
  (hE : Inv (i.ker * E).subschemeι) (hF : Inv (j.ker * F).subschemeι)
  (hEF : j.ker * F = (i.ker * E).comap f.left)
  (hB : Opens.IsBasis (Set.range (fun W : CartierLogOpenAffineChart
    (C := i.ker * E) (D := j.ker * F) f => W.key.1)))
  (hOld : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
  (hNew : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := X) (i := j) (E := F))))
  (h₂ : ∀ x : (E.comap i).subscheme, (E.comap i).subschemeι x ∉ u.opensRange)

private abbrev M (q : ℕ) := exteriorModuleSheaf (D₀ j) q
private abbrev R₀ (q : ℕ) := regularToCartierLogModule (D₀ j) (F.comap j).subschemeι q hJ
private abbrev Q (q : ℕ) := cartierLogAlgebraicComplementMap (v f i j u h)
  (E.comap i).subschemeι q hI h₂
private abbrev r := (homOfLE (closedOpenPreimage_le f i j u h U.1)).op

include hg ht hg' ht' hEF in
theorem cartierResidueOpen_affine (q : ℕ) (s : (A f U)ˣ) (hs : c.t = (s : A f U))
    (x : (cartierLogModule Y (i.ker * E).subschemeι (q+1) hE).val.obj (op (V f U).1)) :
    (cartierResidueSheafMap hF hJ q hNew).val.app (op U.1)
      ((cartierLogNormalizedOpenRestrictionIso f hE hF hB (q+1)).hom.val.app (op U.1) x) =
    (R₀ j F hJ q).val.app (op (j ⁻¹ᵁ U.1))
      ((M j q).val.map (r f i j u h U)
        ((Q f i j u h E hI h₂ q).val.app (op (i ⁻¹ᵁ (V f U).1))
          ((cartierResidueSheafMap hE hI q hOld).val.app (op (V f U).1) x))) := by
  let a₀ := a f i E U c hg ht
  let b₀ := b f j F U c hg' ht'
  obtain ⟨w,rfl⟩ := (a₀.additional.total.sections hE (q+1)).surjective x
  obtain ⟨w',hw,hMap⟩ := cartierResidueOpen_inputNumerator f i j E F U c hg ht hg' ht'
    hE hF hEF hB (q+1) s hs w
  let y := a₀.additional.total.sections hE (q+1) w
  let y' := b₀.additional.total.sections hF (q+1) w'
  let ρ := (cartierResidueSheafMap hE hI q hOld).val.app (op (V f U).1)
  let ρ' := (cartierResidueSheafMap hF hJ q hNew).val.app (op U.1)
  let t := (cartierLogNormalizedOpenRestrictionIso f hE hF hB (q+1)).hom.val.app (op U.1)
  let F₀ z := (R₀ j F hJ q).val.app (op (j ⁻¹ᵁ U.1))
    ((M j q).val.map (r f i j u h U) ((Q f i j u h E hI h₂ q).val.app (op (i ⁻¹ᵁ (V f U).1)) z))
  have h₁ : ρ' (t y) = b₀.residue hF hJ q y' :=
    (congrArg (fun z => ρ' z) hMap).trans (cartierResidueSheafMap_app hF hJ q hNew (Sum.inl b₀) y')
  have hρ : ρ y = a₀.residue hE hI q y :=
    cartierResidueSheafMap_app hE hI q hOld (Sum.inl a₀) y
  have h₃ := affineClosedResidueSection_openSquare f i j u h U c (d f U c)
    a₀.g_conormal b₀.g_conormal (residueChartOnRegularOpen_normal f U c)
    E ht hI F ht' hJ (residueChartOnRegularOpen_boundary f U c) h₂ q s hs w w' hw
  calc
    ρ' (t y) = b₀.residue hF hJ q y' := h₁
    _ = _ := b₀.residue_apply hF hJ q w'
    _ = F₀ (affineClosedResidueSection Y i (V f U) c a₀.g_conormal E ht hI q w) := h₃
    _ = F₀ (a₀.residue hE hI q y) := congrArg F₀ (a₀.residue_apply hE hI q w).symm
    _ = F₀ (ρ y) := congrArg F₀ hρ.symm

#print axioms cartierResidueOpen_affine

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
