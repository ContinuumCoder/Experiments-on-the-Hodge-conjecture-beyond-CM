import MumfordUpstream.CurveCompactCoverLift

/-! A finite collection of actual surface classes spanning one fibre
supplies the jointly split coefficient maps on their common finite cover. -/

namespace MumfordUpstream.CurveTateSurfaceCoefficientSplit

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.CurveCompactCoverLift MumfordUpstream.CurveCoverEquivariantCoefficients
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev Q := ModuleCat.{0} ℚ

local instance (S : TopCat.{0}) : HasFiniteBiproducts (RationalSheaves S) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The classes coming from the finite covering sheets need only
contain a spanning family of the Tate fibre. Averaging over the
common finite monodromy then gives all of the individual sections
needed for simultaneous compact corrections. -/
theorem exists_jointly_split_of_spanning_finitePresentation {S U : TopCat.{0}} (p : U ⟶ S)
    {G : Type} [Group G] [Fintype G] (deck : G → U ≃ₜ U)
    (hdeck : ∀ (g : G) (u : U), p (deck g u) = p u)
    {M₀ L₀ : Q} (ρ : G →* M₀ ≃ₗ[ℚ] M₀) (σ : G →* L₀ ≃ₗ[ℚ] L₀)
    (a : M₀ →ₗ[ℚ] L₀) (ha : ∀ g x, a (ρ g x) = σ g (a x))
    {J : Type} (v : J → L₀) (hv : Submodule.span ℚ (Set.range v) = ⊤)
    (hva : ∀ j, v j ∈ a.range)
    {I : Type} [Fintype I] (F : I → RationalSheaves S) {L : RationalSheaves S}
    (b : ∀ i, F i ⟶ L)
    (eF : (⨁ F) ≅ descendedCoefficients p deck hdeck M₀ ρ)
    (eL : L ≅ descendedCoefficients p deck hdeck L₀ σ)
    (he : biproduct.desc b ≫ eL.hom = eF.hom ≫ descendedCoefficientMap p deck hdeck ρ σ a ha) :
    ∃ s : ∀ i, L ⟶ F i, ∑ i, s i ≫ b i = 𝟙 L := by
  have hs : Function.Surjective a := LinearMap.range_eq_top.mp (by
    apply top_unique
    rw [← hv]
    exact Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hva j))
  obtain ⟨s,hs⟩ := finiteCoverMorphism_split_of_presentation p deck hdeck ρ σ a ha hs
    (biproduct.desc b) eF eL he
  refine ⟨fun i => s ≫ biproduct.π F i,?_⟩
  simpa only [biproduct.desc_eq, Preadditive.comp_sum, Category.assoc] using hs

#print axioms exists_jointly_split_of_spanning_finitePresentation

/-- A spanning value may be compared to the corresponding surface
sheet after a monodromy transport. No common choice of transports for
the different basis values is required. -/
theorem exists_jointly_split_of_transported_finitePresentation {S U : TopCat.{0}} (p : U ⟶ S)
    {G : Type} [Group G] [Fintype G] (deck : G → U ≃ₜ U)
    (hdeck : ∀ (g : G) (u : U), p (deck g u) = p u)
    {M₀ L₀ : Q} (ρ : G →* M₀ ≃ₗ[ℚ] M₀) (σ : G →* L₀ ≃ₗ[ℚ] L₀)
    (a : M₀ →ₗ[ℚ] L₀) (ha : ∀ g x, a (ρ g x) = σ g (a x))
    {J : Type} (v : J → L₀) (hv : Submodule.span ℚ (Set.range v) = ⊤)
    (hva : ∀ j, ∃ g : G, σ g (v j) ∈ a.range)
    {I : Type} [Fintype I] (F : I → RationalSheaves S) {L : RationalSheaves S}
    (b : ∀ i, F i ⟶ L)
    (eF : (⨁ F) ≅ descendedCoefficients p deck hdeck M₀ ρ)
    (eL : L ≅ descendedCoefficients p deck hdeck L₀ σ)
    (he : biproduct.desc b ≫ eL.hom = eF.hom ≫ descendedCoefficientMap p deck hdeck ρ σ a ha) :
    ∃ s : ∀ i, L ⟶ F i, ∑ i, s i ≫ b i = 𝟙 L := by
  apply exists_jointly_split_of_spanning_finitePresentation p deck hdeck ρ σ a ha v hv _ F b eF eL he
  intro j
  obtain ⟨g,x,hx⟩ := hva j
  refine ⟨ρ g⁻¹ x,?_⟩
  rw [ha,hx]
  change (σ g⁻¹ * σ g) (v j) = v j
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl

#print axioms exists_jointly_split_of_transported_finitePresentation

end
end MumfordUpstream.CurveTateSurfaceCoefficientSplit
