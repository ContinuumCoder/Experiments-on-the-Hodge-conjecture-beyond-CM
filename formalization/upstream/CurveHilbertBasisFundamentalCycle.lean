import MumfordUpstream.CurveFlatFamilyFundamentalCycle
import MumfordUpstream.CurveSurfaceHilbertFamily
import MumfordUpstream.ProjectiveNativeCycleNormalization
import MumfordUpstream.BettiPushforward

/-! A reduced Hilbert fibre representing an actual integral surface has
exactly the rational cycle chosen in Conte–Murre's basis. -/

namespace MumfordUpstream.CurveFlatFamilyFundamentalCycle

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Betti MumfordUpstream.CurvePrincipalFiberTrace
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The classifying fibre gives the original geometric cycle, including its
multiplicity, after transporting the ambient scheme back to the fibre. -/
theorem subschemeCycle_eq_surfaceBasisCycle {F : Variety} (D : DimensionCycleSupport F 2)
    (I : F.toOver.left.IdealSheafData) [IsNoetherian I.subscheme]
    (e : D.scheme ≅ I.subscheme) (he : e.hom ≫ I.subschemeι = D.inclusion)
    (hd : 2 + 2 = TranscendenceDimension.schemeTranscendenceDimension F.structureMap) :
    subschemeCycle F.toOver I 2 = projectiveGradedCycle F 2 2 hd (Finsupp.single D 1) := by
  let : Nonempty I.subscheme := ⟨e.hom (genericPoint D.scheme)⟩
  let : IsIntegral I.subscheme := isIntegral_of_isOpenImmersion e.inv
  let u := PresentationGradedCycle.BundleCycles.presentationDimensionPoint F.presentation 2 2 hd
    (Integral.PresentationCycleComparison.BundleCycles.integralVarietyPresentationSupport F 2 D)
  have hg : I.subschemeι (genericPoint I.subscheme) = u.val := by
    rw [← genericPoint_eq_of_isOpenImmersion e.hom]
    change (e.hom ≫ I.subschemeι) (genericPoint D.scheme) = _
    rw [he]
    exact reducedSupport_genericPoint_eq D.val
  have hD : SupportDimension.supportTranscendenceDimension
      (irreducibleSetEquivPoints.symm (I.subschemeι (genericPoint I.subscheme))) F.toOver.hom = 2 := by
    rw [hg]
    exact u.property
  rw [subschemeCycle_of_integral F.toOver I 2 hD]
  change Finsupp.single _ _ = Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single D 1))
  rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single]
  exact congrArg (fun x : SchemeDimensionCyclePoint F.structureMap 2 => Finsupp.single x (1 : ℚ))
    (Subtype.ext hg)

#print axioms subschemeCycle_eq_surfaceBasisCycle

end
end MumfordUpstream.CurveFlatFamilyFundamentalCycle
