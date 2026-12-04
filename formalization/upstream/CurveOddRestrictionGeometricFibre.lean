import MumfordUpstream.CurveOddRestrictionFibre
import MumfordUpstream.ProjectiveCurveSNCProductCharts

/-! Normalization of the stalk image in geometric fibre coordinates. -/

namespace MumfordUpstream.CurveOddRestrictionGeometricFibre

open CategoryTheory Limits TopologicalSpace TopCat.Presheaf
open Mumford Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open MumfordUpstream.CurveMarkedOpenLeray MumfordUpstream.CurveDirectImageStalkNaturality
open MumfordUpstream.CurveOddRestrictionFibre MumfordUpstream.CurveOddCoefficientImage
open MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C (S : TopCat.{0}) := RationalSheaves S
local instance (S : TopCat.{0}) : HasDerivedCategory (C S) := HasDerivedCategory.standard _
private abbrev T {S : TopCat.{0}} (s : S) := TopCat.Sheaf.forget R S ⋙ stalkFunctor R s
private abbrev H (S : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.homologyFunctor (C S) n
private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :=
  Functor.singularCohomologyPullback Q f n

variable {X U S F V : TopCat.{0}}
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace U] [StronglyLocallyContractibleSpace U] [MetrizableSpace U]
  (i : U ⟶ X) (f : X ⟶ S) (d : X ⟶ X) (hd : d ≫ f = f)
  (J : InjectiveResolution (constantRationalSheaf X))
  (I : InjectiveResolution (constantRationalSheaf U))
  (s : S) (n : ℕ)

private abbrev M := (H S (n : ℤ)).obj (directImageConstant f)
private abbrev φ := (H S (n : ℤ)).map ((𝟙 _ - sourceOverEndomorphism f d hd) ≫ sourceRestriction i f)

variable (β : F ≅ fiberSpace f s) (γ : V ≅ fiberSpace (i ≫ f) s)
  (r : V ⟶ F) (δ : F ⟶ F)
  (hr : γ.hom ≫ sourceRestriction_fibreMap i f s = r ≫ β.hom)
  (hδ : δ ≫ β.hom = β.hom ≫ fibreEndomorphism f d hd s)

include hr hδ in
private theorem oddSquare :
    (T s).map (φ i f d hd n) ≫ derivedStalkToFiberBetti (i ≫ f) I n s ≫ pull γ.hom n =
      derivedStalkToFiberBetti f J n s ≫ pull β.hom n ≫ (𝟙 _ - pull δ n) ≫ pull r n := by
  have hR : pull (sourceRestriction_fibreMap i f s) n ≫ pull γ.hom n =
      pull β.hom n ≫ pull r n := by
    rw [← Functor.singularCohomologyPullback_comp,← Functor.singularCohomologyPullback_comp,hr]
  have hD : pull (fibreEndomorphism f d hd s) n ≫ pull β.hom n = pull β.hom n ≫ pull δ n := by
    rw [← Functor.singularCohomologyPullback_comp,← Functor.singularCohomologyPullback_comp,hδ]
  have hD' : (𝟙 _ - pull (fibreEndomorphism f d hd s) n) ≫ pull β.hom n = pull β.hom n ≫ (𝟙 _ - pull δ n) := by
    rw [Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,hD]
  have hO : (T s).map (φ i f d hd n) ≫ derivedStalkToFiberBetti (i ≫ f) I n s =
      derivedStalkToFiberBetti f J n s ≫ (𝟙 _ - pull (fibreEndomorphism f d hd s) n) ≫
        pull (sourceRestriction_fibreMap i f s) n :=
    sourceOddRestriction_stalkToFibre i f d hd J I n s
  let tail := pull γ.hom n
  calc
    _ = ((T s).map (φ i f d hd n) ≫ derivedStalkToFiberBetti (i ≫ f) I n s) ≫ tail :=
      (Category.assoc _ _ _).symm
    _ = (derivedStalkToFiberBetti f J n s ≫ (𝟙 _ - pull (fibreEndomorphism f d hd s) n) ≫
        pull (sourceRestriction_fibreMap i f s) n) ≫ tail := congrArg (· ≫ tail) hO
    _ = _ := by
      simp only [Category.assoc]
      rw [hR,← Category.assoc (𝟙 _ - pull (fibreEndomorphism f d hd s) n),hD',Category.assoc]

private def geometricStalkIso (basis : ContractibleProductChartBasis f) :
    (T s).obj (M f n) ≅ Basic.singularCohomology Q F n := by
  let : IsIso (derivedStalkToFiberBetti f J n s) := derivedStalkToFiberBetti_isIso f J n s (by
    intro V hs
    obtain ⟨U,hu,hUV,_,hP⟩ := basis s V hs
    exact ⟨U,hu,hUV,hP s hu⟩)
  exact asIso (derivedStalkToFiberBetti f J n s) ≪≫
    (Functor.singularCohomologyFunctor Q n).mapIso β.op

private theorem geometricStalkIso_hom (basis : ContractibleProductChartBasis f) :
    (geometricStalkIso f J s n β basis).hom = derivedStalkToFiberBetti f J n s ≫ pull β.hom n := rfl

include I hr hδ in
/-- Stalk comparison in the cohomology of the specified geometric fibre,
in the normalization of the odd restriction map. -/
theorem exists_geometricOddImageStalkEquiv
    (b₀ : ContractibleProductChartBasis f) (b₁ : ContractibleProductChartBasis (i ≫ f)) :
    ∃ (e₀ : (T s).obj (M f n) ≃ₗ[ℚ] Basic.singularCohomology Q F n)
      (e : (T s).obj (image (φ i f d hd n)) ≃ₗ[ℚ] ((pull r n).hom.comp (rationalOddPart (pull δ n).hom)).range),
      (∀ x, e₀ x = (pull β.hom n) (derivedStalkToFiberBetti f J n s x)) ∧
      ∀ x, e ((T s).map (factorThruImage (φ i f d hd n)) x) =
        oddRestrictionQuotient (pull δ n).hom (pull r n).hom (e₀ x) := by
  let E₀ := geometricStalkIso f J s n β b₀
  let E₁ := geometricStalkIso (i ≫ f) I s n γ b₁
  let e₀ := E₀.toLinearEquiv
  let e₁ := E₁.toLinearEquiv
  have hSquare (x : (T s).obj (M f n)) :
      e₁ ((T s).map (φ i f d hd n) x) = pull r n (e₀ x - pull δ n (e₀ x)) := by
    have h' := oddSquare i f d hd J I s n β γ r δ hr hδ
    have hx := ConcreteCategory.congr_hom h' x
    exact hx
  refine ⟨e₀,nativeOddImageStalkEquiv s (φ i f d hd n) e₀ e₁ (pull δ n).hom (pull r n).hom hSquare, ?_, ?_⟩
  · intro x
    rfl
  · exact nativeOddImageStalkEquiv_factorThruImage s (φ i f d hd n) e₀ e₁ (pull δ n).hom (pull r n).hom hSquare

#print axioms exists_geometricOddImageStalkEquiv

end
end MumfordUpstream.CurveOddRestrictionGeometricFibre
