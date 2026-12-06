import MumfordUpstream.CartierResidueOpenClosedSection
import MumfordUpstream.AlgebraicExteriorOpenPushforward
import MumfordUpstream.AnalyticCartierComplement

/-! On the common regular closed affine open, the two actual residue
sections agree after the regular identification of the target. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

variable {X Y : Over complexBase} {C D : Scheme.{0}}
  (f : X ⟶ Y) [IsOpenImmersion f.left] (i : C ⟶ Y.left) (j : D ⟶ X.left)
  [IsClosedImmersion i] [IsClosedImmersion j]
  (u : D ⟶ C) [IsOpenImmersion u] (h : j ≫ f.left = u ≫ i) (U : X.left.affineOpens)

private abbrev V : Y.left.affineOpens := ⟨f.left ''ᵁ U.1,U.2.image_of_isOpenImmersion f.left⟩
private abbrev A := Γ(Y.left,(V f U).1)
private abbrev B := Γ(X.left,U.1)
private abbrev W := i ⁻¹ᵁ (V f U).1
private abbrev W' := j ⁻¹ᵁ U.1
private abbrev C₀ : Over complexBase := Over.mk (i ≫ Y.hom)
private abbrev D₀ : Over complexBase := Over.mk (j ≫ X.hom)
private abbrev v := closedAffineOpenMap f i j u h
local instance residueOpenSquareIsOpen : IsOpenImmersion (v f i j u h).left :=
  inferInstanceAs (IsOpenImmersion u)
private abbrev p := closedSectionAlgebraMap Y i (V f U).1
private abbrev r := (homOfLE (closedOpenPreimage_le f i j u h U.1)).op

local instance oldResidueOpenSquareScalar : Algebra ℂ Γ(C,W f i U) :=
  specSectionScalarAlgebra (i ≫ Y.hom) (W f i U)

private abbrev Inv {S E : Scheme.{0}} (c : E ⟶ S) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
  (a : AffineCrossingData (A f U) ι) (b : AffineCrossingData (B U) κ)
  (hg : conormalIdeal Y i (op (V f U).1) = Ideal.span {a.g})
  (hg' : conormalIdeal X j (op U.1) = Ideal.span {b.g})
  (hG : b.g = logOpenImageAlgEquiv f U.1 a.g)
  (E : Y.left.IdealSheafData) (hE : E.ideal (V f U) = Ideal.span {a.t})
  (hI : Inv (E.comap i).subschemeι)
  (F : X.left.IdealSheafData) (ht' : F.ideal U = Ideal.span {b.t})
  (hF : Inv (F.comap j).subschemeι) (hT : b.t = 1)
  (h₂ : ∀ x : (E.comap i).subscheme, (E.comap i).subschemeι x ∉ u.opensRange)

private abbrev M (q : ℕ) := exteriorModuleSheaf (D₀ j) q
private abbrev R₀ (q : ℕ) := regularToCartierLogModule (D₀ j) (F.comap j).subschemeι q hF
private abbrev Q (q : ℕ) := cartierLogAlgebraicComplementMap (v f i j u h)
  (E.comap i).subschemeι q hI h₂

include hG hT in
theorem affineClosedResidueSection_openSquare (q : ℕ) (s : (A f U)ˣ) (hs : a.t = (s : A f U))
    (w : logNumeratorLattice (K := ℂ) (q+1) (a.g*a.t))
    (w' : logNumeratorLattice (K := ℂ) (q+1) (b.g*b.t))
    (hw : w'.val = (logOpenImageAlgEquiv f U.1) (↑(s⁻¹) : A f U) •
      exteriorFormsEquivOfAlgEquiv (logOpenImageAlgEquiv f U.1) (q+1) w.val) :
    affineClosedResidueSection X j U b hg' F ht' hF q w' =
      (R₀ j F hF q).val.app (op (W' j U))
        ((M j q).val.map (r f i j u h U)
          ((Q f i j u h E hI h₂ q).val.app (op (W f i U))
            (affineClosedResidueSection Y i (V f U) a hg E hE hI q w))) := by
  let u₀ : Γ(C,W f i U)ˣ := Units.map (p f i U).toMonoidHom s
  have hu₀ : p f i U a.t = u₀.val := congrArg (p f i U) hs
  let x := nativeExteriorSection (C₀ i) q (W f i U)
    ((u₀⁻¹).val • (affineClosedResidueNumerator Y i (V f U) a hg q w).val)
  let w₀ := affineClosedResidueSection Y i (V f U) a hg E hE hI q w
  let m := Q f i j u h E hI h₂ q
  let k := v f i j u h
  let s₀ := regularToCartierLogModule (C₀ i) (E.comap i).subschemeι q hI
  have hOld : w₀ = s₀.val.app (op (W f i U)) x :=
    affineClosedResidueSection_unit Y i (V f U) a hg E hE hI q w u₀ hu₀
  have hm : s₀ ≫ m = exteriorModuleSheafToPushforward k q :=
    (cartierLogAlgebraicComplementMap_comp_regular k (E.comap i).subschemeι q hI h₂).trans
      (exteriorModuleSheafToPushforward_eq_openAdjunct k q)
  have hm' := congrArg (fun z => z.val.app (op (W f i U)) x) hm
  have hClosed := closedOpenExteriorPullback_section f i j u h U.1 q
    ((u₀⁻¹).val • (affineClosedResidueNumerator Y i (V f U) a hg q w).val)
  have hNew := affineClosedResidueSection_open_unit f i j u h U a b hg hg' hG F ht' hF hT q s w w' hw
  change _ = (R₀ j F hF q).val.app (op (W' j U)) ((M j q).val.map (r f i j u h U) (m.val.app (op (W f i U)) w₀))
  rw [hOld]
  change (m.val.app (op (W f i U)) (s₀.val.app (op (W f i U)) x)) =
    (exteriorModuleSheafToPushforward k q).val.app (op (W f i U)) x at hm'
  rw [hm',hClosed]
  exact hNew

#print axioms affineClosedResidueSection_openSquare

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
