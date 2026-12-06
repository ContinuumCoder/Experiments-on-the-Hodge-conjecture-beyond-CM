import MumfordUpstream.CartierResidueSheafSequence
import MumfordUpstream.AdditiveSheafBasisExactness
import MumfordUpstream.TwoTermResidueSequence
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! The residue sequence of logarithmic de Rham terms in consecutive
degrees, with the negative differential on the shifted strict term. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3250000
set_option maxRecDepth 10000

variable {Y : Over complexBase} {D : Scheme.{0}} {i : D ⟶ Y.left} [IsClosedImmersion i]
  {E : Y.left.IdealSheafData}

private abbrev Ab := AddCommGrpCat.{0}
private abbrev D₀ : Over complexBase := Over.mk (i ≫ Y.hom)
private abbrev H {Z : Scheme.{0}} (I : Z.IdealSheafData) := Invertible.Scheme.Modules.IsInvertible
  (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev L {Z : Over complexBase} (I : Z.left.IdealSheafData) (h : H I) (q : ℕ) :=
  cartierLogModule Z I.subschemeι q h
private abbrev F (Z : Scheme.{0}) := SheafOfModules.toSheaf Z.ringCatSheaf
private abbrev chartOpen : CartierResidueChart Y i E → Y.left.Opens := CartierResidueChart.openSet
private abbrev P (h : H (E.comap i)) (k : ℕ) : Y.left.Modules :=
  (Scheme.Modules.pushforward i).obj (L (Z := D₀ (i := i)) (E.comap i) h k)

variable (hT : H (i.ker*E)) (hD : H (E.comap i)) (q : ℕ)
  (hBasis : Opens.IsBasis (Set.range (chartOpen (Y := Y) (i := i) (E := E))))

private abbrev Sh (Z : Scheme.{0}) := Z.toTopCat.Sheaf Ab

private def pushClosedSheafMap {X Z : Scheme.{0}} (j : X ⟶ Z)
    {A B : X.Modules} (f : (F X).obj A ⟶ (F X).obj B) :
    (F Z).obj ((Scheme.Modules.pushforward j).obj A) ⟶
    (F Z).obj ((Scheme.Modules.pushforward j).obj B) := by
  change (TopCat.Sheaf.pushforward Ab j.base).obj ((F X).obj A) ⟶
    (TopCat.Sheaf.pushforward Ab j.base).obj ((F X).obj B)
  exact (TopCat.Sheaf.pushforward Ab j.base).map f

private def pushedStrictDifferential
    (hStrict : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart (D₀ (i := i)) (E.comap i) => V.U.1))) :
    (F Y.left).obj (P (i := i) hD q) ⟶ (F Y.left).obj (P (i := i) hD (q+1)) :=
  pushClosedSheafMap i
    (cartierLogDifferentialOnBasis (Z := D₀ (i := i)) (I := E.comap i) hD q hStrict)

theorem cartierResidueSheafMap_comm
    (hCross : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart Y (i.ker*E) => V.U.1)))
    (hStrict : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart (D₀ (i := i)) (E.comap i) => V.U.1))) :
    cartierLogDifferentialOnBasis hT (q+1) hCross ≫
        (F Y.left).map (cartierResidueSheafMap hT hD (q+1) hBasis) =
      (F Y.left).map (cartierResidueSheafMap hT hD q hBasis) ≫
        (-pushedStrictDifferential (i := i) hD q hStrict) := by
  apply InducedCategory.hom_ext
  apply TopCat.Sheaf.hom_ext ((F Y.left).obj (L (i.ker*E) hT (q+1))).obj
    ((F Y.left).obj (P (i := i) hD (q+1))) hBasis
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  let V := chartOpen U
  let r₀ := cartierResidueSheafMap hT hD q hBasis
  let r₁ := cartierResidueSheafMap hT hD (q+1) hBasis
  let d₀ := cartierLogDifferentialOnBasis hT (q+1) hCross
  let d₁ := cartierLogDifferentialOnBasis (Z := D₀ (i := i)) (I := E.comap i) hD q hStrict
  change r₁.val.app (op V) (d₀.hom.app (op V) x) =
    - d₁.hom.app (op (i ⁻¹ᵁ V)) (r₀.val.app (op V) x)
  rw [show r₁.val.app (op V) (d₀.hom.app (op V) x) = _ from
    cartierResidueSheafMap_app hT hD (q+1) hBasis U _,
    show r₀.val.app (op V) x = _ from cartierResidueSheafMap_app hT hD q hBasis U x]
  cases U with
  | inl U =>
    let α := U.additional.total
    obtain ⟨w,rfl⟩ := (α.sections hT (q+1)).surjective x
    change U.residue hT hD (q+1) (d₀.hom.app (op U.U.1) (α.sections hT (q+1) w)) =
      -(d₁.hom.app (op (i ⁻¹ᵁ U.U.1)) (U.residue hT hD q (α.sections hT (q+1) w)))
    have hw := cartierLogDifferentialOnBasis_app hT (q+1) hCross α w
    rw [hw]
    exact U.residue_numerator_differential hT hD q hStrict w
  | inr U =>
    let := closedPushforward_sections_subsingleton i
      (L (Z := D₀ (i := i)) (E.comap i) hD (q+1)) U.val.U.1 U.property
    exact Subsingleton.elim _ _

variable (hE : H E)
  (hAdditional : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))

private def row (k : ℕ) : ShortComplex (Sh Y.left) := by
  let S := cartierResidueSheafSequence hT hD k hBasis hE hAdditional
  refine ShortComplex.mk ((F Y.left).map S.f) ((F Y.left).map S.g) ?_
  apply InducedCategory.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg (fun f : S.X₁ ⟶ S.X₃ => f.val.app V x) S.zero

theorem cartierResidueSheafSequence_additive_shortExact :
    (row hT hD hBasis hE hAdditional q).ShortExact := by
  let S := cartierResidueSheafSequence hT hD q hBasis hE hAdditional
  have hG (U : CartierResidueChart Y i E) : (S.g.val.app (op U.openSet) : _ → _) = U.residue hT hD q :=
    funext (cartierResidueSheafMap_app hT hD q hBasis U)
  apply AdditiveSheafBasisExactness.shortExact_of_basisSections chartOpen hBasis (row hT hD hBasis hE hAdditional q)
  · intro U
    exact (U.exact_sections hT hD q hE hAdditional).1
  · intro U
    change Function.Exact (S.f.val.app (op U.openSet)) (S.g.val.app (op U.openSet))
    rw [hG]
    exact (U.exact_sections hT hD q hE hAdditional).2.1
  · intro U
    change Function.Surjective (S.g.val.app (op U.openSet))
    rw [hG]
    exact (U.exact_sections hT hD q hE hAdditional).2.2

variable
  (hExc : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart Y E => V.U.1)))
  (hCross : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart Y (i.ker*E) => V.U.1)))
  (hStrict : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart (D₀ (i := i)) (E.comap i) => V.U.1)))

def cartierResidueRowsDifferential : row hT hD hBasis hE hAdditional q ⟶ row hT hD hBasis hE hAdditional (q+1) where
  τ₁ := cartierLogDifferentialOnBasis hE (q+1) hExc
  τ₂ := cartierLogDifferentialOnBasis hT (q+1) hCross
  τ₃ := -pushedStrictDifferential (i := i) hD q hStrict
  comm₁₂ := (cartierLogAdditionalDivisorInclusion_comm hE hT (q+1) hAdditional hExc hCross).symm
  comm₂₃ := cartierResidueSheafMap_comm hT hD q hBasis hCross hStrict

def cartierResidueTwoTermSequence (n : ℤ) : ShortComplex (CochainComplex.Plus (Y.left.toTopCat.Sheaf Ab)) :=
  TwoTermResidueSequence.twoTermSequence (row hT hD hBasis hE hAdditional q)
    (row hT hD hBasis hE hAdditional (q+1))
    (cartierResidueRowsDifferential hT hD q hBasis hE hAdditional hExc hCross hStrict) n

theorem cartierResidueTwoTermSequence_X₃ (n : ℤ) :
    (cartierResidueTwoTermSequence hT hD q hBasis hE hAdditional hExc hCross hStrict n).X₃ =
      Mumford.TwoTermHypercohomology.twoTerm
        (-((TopCat.Sheaf.pushforward Ab i.base).map
          (cartierLogDifferentialOnBasis (Z := D₀ (i := i)) (I := E.comap i) hD q hStrict))) n := rfl

theorem cartierResidueTwoTermSequence_shortExact (n : ℤ) :
    ((cartierResidueTwoTermSequence hT hD q hBasis hE hAdditional hExc hCross hStrict n).map
      (CochainComplex.Plus.ι _)).ShortExact :=
  TwoTermResidueSequence.twoTermSequence_shortExact _ _ _
    (cartierResidueSheafSequence_additive_shortExact hT hD q hBasis hE hAdditional)
    (cartierResidueSheafSequence_additive_shortExact hT hD (q+1) hBasis hE hAdditional) n

#print axioms cartierResidueSheafMap_comm
#print axioms cartierResidueTwoTermSequence_shortExact

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
