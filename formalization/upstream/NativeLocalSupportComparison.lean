import MumfordUpstream.DerivedExactTruncation
import MumfordUpstream.LocalSupportInjective
import MumfordUpstream.CurveConstantExtension
import Mumford.RationalCoefficientSheaves
import Mumford.ClosedSupportOrientation

/-! # The native rational support sheaf and relative singular cohomology -/

namespace MumfordUpstream.NativeLocalSupportComparison

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open Mumford.RationalCoefficientSheaves Mumford.ClosedSupportOrientation
open Mumford.CurveCompactImage Mumford.CurveConstantExtension
open MumfordUpstream.DerivedExactTruncation MumfordUpstream.LocalSupportInjective
open OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev UQ : Coeff ⥤ Ab := forget₂ _ _

local instance rationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _
local instance additiveHasDerived (X : TopCat.{0}) : HasDerivedCategory (X.Sheaf Ab) :=
  HasDerivedCategory.standard _
local instance addPushforwardAdditive {Y X : TopCat.{0}} (j : Y ⟶ X) :
    (TopCat.Sheaf.pushforward Ab j).Additive where
  map_add := by intros; rfl

private abbrev supportH {U X : TopCat.{0}} (j : U ⟶ X) (n : ℤ) :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves X) n).obj (rationalSupportSheafComplex j)

private def nativeSupportInjectiveIso (X : TopCat.{0}) (U : Opens X) (n : ℤ) (hn : 1 < n) :=
  let j := U.inclusion'
  let A := constantRationalComplex (TopCat.of U)
  let F := rationalSheafForget X
  let H := DerivedCategory.Plus.homologyFunctor (X.Sheaf Ab) (n - 1)
  let P := (TopCat.Sheaf.pushforward Ab j).rightDerivedFunctorPlus
  let e := (rationalSheafForgetDerivedPushforwardIso j).app A ≪≫
    P.mapIso (rightDerivedSingleTransport (rationalSheafForget _) (rationalSheafForgetConstantIso _) 0)
  F.mapIso (localComplementToSupportIso j n hn).symm ≪≫
    (exactDerivedCohomologyIso F (untruncatedDeligneComplex j) (n - 1)).symm ≪≫ H.mapIso e ≪≫
    additiveDirectImageToInjectiveSupportIso X U n hn

/-- In support degrees at least two, the native rational support complex and
the sheafified relative rational singular cohomology agree on the ambient site. -/
def nativeRelativeSupportIso (X : TopCat.{0}) [T2Space X] [∀ V : Opens X, ParacompactSpace V]
    (hX : ∀ (x : X) (V : Opens X), x ∈ V →
      ∃ W : Opens X, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V)
    (S : Set X) (hS : IsClosed S) (n : ℕ) (hn : 1 < n) :
    (rationalSheafForget X).obj (supportH (⟨Sᶜ, hS.isOpen_compl⟩ : Opens X).inclusion' (n : ℤ)) ≅
      supportRelativeCohomologySheaf X S n :=
  nativeSupportInjectiveIso X ⟨Sᶜ, hS.isOpen_compl⟩ (n : ℤ) (by exact_mod_cast hn) ≪≫
    injectiveSupportCohomologySheafIsoRelative X hX S hS n

private def rationalSheafHomOfAdditiveHom {X : TopCat.{0}} {F G : RationalSheaves X}
    (f : (rationalSheafForget X).obj F ⟶ (rationalSheafForget X).obj G) : F ⟶ G :=
  ⟨{ app := fun V => ModuleCat.ofHom (AddMonoidHom.toRatLinearMap
        (show F.obj.obj V →+ G.obj.obj V from (f.hom.app V).hom))
     naturality := by
       intro V W g
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro x
       exact ConcreteCategory.congr_hom (f.hom.naturality g) x }⟩

/-- An additive isomorphism between the underlying sheaves of rational
vector spaces is rational-linear, open by open. -/
def rationalSheafIsoOfAdditiveIso {X : TopCat.{0}} {F G : RationalSheaves X}
    (e : (rationalSheafForget X).obj F ≅ (rationalSheafForget X).obj G) : F ≅ G where
  hom := rationalSheafHomOfAdditiveHom e.hom
  inv := rationalSheafHomOfAdditiveHom e.inv
  hom_inv_id := by
    apply Sheaf.hom_ext
    ext V x
    exact ConcreteCategory.congr_hom
      (congrArg (fun f : (rationalSheafForget X).obj F ⟶ (rationalSheafForget X).obj F => f.hom.app V)
        e.hom_inv_id) x
  inv_hom_id := by
    apply Sheaf.hom_ext
    ext V x
    exact ConcreteCategory.congr_hom
      (congrArg (fun f : (rationalSheafForget X).obj G ⟶ (rationalSheafForget X).obj G => f.hom.app V)
        e.inv_hom_id) x

/-- An orientation on the relative singular cohomology sheaf gives the
orientation of the genuine rational support cohomology sheaf. -/
def nativeSupportOrientationOfRelative {E X : TopCat.{0}} [T2Space X] [∀ V : Opens X, ParacompactSpace V]
    (hX : ∀ (x : X) (V : Opens X), x ∈ V →
      ∃ W : Opens X, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V)
    (i : E ⟶ X) (hi : Topology.IsClosedEmbedding i) (n : ℕ) (hn : 1 < n)
    (e : (TopCat.Sheaf.pushforward Ab i).obj
        ((constantSheaf (Opens.grothendieckTopology E) Ab).obj (AddCommGrpCat.of ℚ)) ≅
      supportRelativeCohomologySheaf X (Set.range i) n) :
    (rationalSheafPushforward i).obj (constantRationalSheaf E) ≅
      supportH (⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩ : Opens X).inclusion' (n : ℤ) :=
  rationalSheafIsoOfAdditiveIso ((rationalSheafForgetPushforwardIso i).app (constantRationalSheaf E) ≪≫
    (TopCat.Sheaf.pushforward Ab i).mapIso (rationalSheafForgetConstantIso E) ≪≫ e ≪≫
    (nativeRelativeSupportIso X hX (Set.range i) hi.isClosed_range n hn).symm)

/-- Relative singular purity and orientation assemble to the native
derived Thom isomorphism used to define the degree-shifted Leray map. -/
def nativeDerivedOrientationOfRelative {E X : TopCat.{0}} [T2Space X] [∀ V : Opens X, ParacompactSpace V]
    (hX : ∀ (x : X) (V : Opens X), x ∈ V →
      ∃ W : Opens X, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V)
    (i : E ⟶ X) (hi : Topology.IsClosedEmbedding i) (r : ℕ) (hr : 1 < r)
    (V : Opens X) (hV : (V : Set X) = (Set.range i)ᶜ)
    (hconn : HasConnectedPreimageBasis V.inclusion')
    (hp : ∀ n : ℕ, 1 < n → n ≠ r → IsZero (supportRelativeCohomologySheaf X (Set.range i) n))
    (e : (TopCat.Sheaf.pushforward Ab i).obj
        ((constantSheaf (Opens.grothendieckTopology E) Ab).obj (AddCommGrpCat.of ℚ)) ≅
      supportRelativeCohomologySheaf X (Set.range i) r) :
    ((derivedRationalPushforward i).obj (constantRationalComplex E))⟦-(r : ℤ)⟧ ≅
      rationalSupportSheafComplex V.inclusion' := by
  obtain rfl : V = (⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩ : Opens X) := Opens.ext hV
  let j := (⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩ : Opens X).inclusion'
  let K := rationalSupportSheafComplex j
  have hj : Topology.IsOpenEmbedding j := (⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩ : Opens X).isOpenEmbedding
  let : K.IsGE 2 := support_isGE_two_of_degreeZeroIso j
    (derivedRestriction_degreeZero_isIso j hj (constantSheafRestriction_isIso j hconn))
  have hn (n : ℤ) (hne : n ≠ (r : ℤ)) : IsZero (supportH j n) := by
    by_cases h2 : n < 2
    · exact DerivedCategory.Plus.isZero_homology_of_isGE K 2 n h2
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
      have hm : 1 < m := by omega
      have hmr : m ≠ r := by omega
      have hz := (nativeRelativeSupportIso X hX (Set.range i) hi.isClosed_range m hm).isZero_iff.mpr
        (hp m hm hmr)
      apply (IsZero.iff_id_eq_zero _).2
      apply Sheaf.hom_ext
      ext W x
      let F := (rationalSheafForget X).obj (supportH j (m : ℤ))
      have he : 𝟙 F = 0 := hz.eq_of_src _ _
      exact ConcreteCategory.congr_hom (congrArg (fun f : F ⟶ F => f.hom.app W) he) x
  let : K.IsGE (r : ℤ) := (K.isGE_ι_obj_iff _).1 ((DerivedCategory.isGE_iff _ _).2
    fun n h => hn n (by omega))
  let : K.IsLE (r : ℤ) := (K.isLE_ι_obj_iff _).1 ((DerivedCategory.isLE_iff _ _).2
    fun n h => hn n (by omega))
  exact nativeDerivedOrientation i hi j r (nativeSupportOrientationOfRelative hX i hi r hr e)

#print axioms nativeRelativeSupportIso
#print axioms nativeSupportOrientationOfRelative
#print axioms nativeDerivedOrientationOfRelative

end

end MumfordUpstream.NativeLocalSupportComparison
