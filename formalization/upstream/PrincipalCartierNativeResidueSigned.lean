import MumfordUpstream.PrincipalCartierResidueSigned
import MumfordUpstream.AnalyticTransportedSignedResidue

/-! The signed Cartier residue with the given structure map on the divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.SheafStalkwiseSubcomplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

variable {Y V D : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  [IsIntegral V.left] [Smooth V.hom] [IsIntegral D.left] [Smooth D.hom]
  (j : V ⟶ Y) [IsOpenImmersion j.left] (f : D ⟶ Y) [IsClosedImmersion f.left]

private abbrev i := f.left
private abbrev c := f.left.ker.subschemeι
private abbrev f₀ := closedMapFromComposedStructure Y f.left
local instance principalNativeComposedSmooth : Smooth (f.left ≫ Y.hom) :=
  (Over.w f).symm ▸ (inferInstance : Smooth D.hom)

private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)

variable (hI : Inv (i f).ker) (hT : Inv ((i f).ker * ⊤)) (hD : Inv ((⊤ : Y.left.IdealSheafData).comap (i f)))
  (hE : Inv (⊤ : Y.left.IdealSheafData))
  (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i f) (E := ⊤))))
  (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y ⊤ (i f).ker => U.U.1)))
  (hDis : ∀ x, c f x ∉ j.left.opensRange)

private abbrev T (Y : Over complexBase) := schemeComplexPointsFunctor.obj Y
private abbrev A (q : ℕ) := analyticCartierLogAdditiveTerm (c f) hI q
private abbrev m := analyticCartierLogOrdinaryTermMap j (c f) hI hDis
private abbrev stalk (x : T Y) := TopCat.Sheaf.forget AddCommGrpCat.{0} (T Y) ⋙
  TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x

variable [∀ q, Mono (m j f hI hDis q)]
  (hd : ∀ (q : ℕ) (x : T Y) (a : (stalk x).obj (A f hI q)),
    ∃ b : (stalk x).obj (A f hI (q+1)),
      (stalk x).map (m j f hI hDis (q+1)) b =
        (stalk x).map (m j f hI hDis q ≫ (analyticOpenHolomorphicCochains j).d q (q+1)) a)

private abbrev L := analyticCartierLogCochain j (c f) hI hDis hd
private abbrev r := principalCartierOrdinaryResidue (i f) hI hT hD hE hB hA

def principalCartierNativeResidue (q : ℕ) :=
  r f hI hT hD hE hB hA q ≫ (analyticResidueOrdinaryCoefficientTransport f q).hom

theorem principalCartierNativeResidue_signed_of_normalization
    (s : ∀ q : ℕ, (L j f hI hDis hd).X (q+1) ⟶ (analyticClosedOrdinaryComplex f).X q)
    (hs : ∀ q, s q = principalCartierNativeResidue f hI hT hD hE hB hA q)
    (hRange : Set.range j.left = (Set.range (c f))ᶜ)
    (hOff : Set.range (schemeComplexPoints.map j) ⊆ (Set.range (schemeComplexPoints.map (f₀ f)))ᶜ)
    (hCover : PrincipalResidueChartCover j (i f)) (q : ℕ) :
    (L j f hI hDis hd).d (q+1) (q+2) ≫ s (q+1) =
      s q ≫ (-(analyticClosedOrdinaryComplex f).d q (q+1)) := by
  rw [hs (q+1),hs q]
  exact analyticTransportedResidue_signed f (L := L j f hI hDis hd) (r f hI hT hD hE hB hA)
    (principalCartierOrdinaryResidue_signed j (i f) hI hT hD hE hB hA hDis hd hRange hOff hCover) q

#print axioms principalCartierNativeResidue_signed_of_normalization

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
