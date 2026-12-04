import MumfordUpstream.CyclicPeriodNativeUnitaryOrbit
import MumfordUpstream.QuaternionPrimitivePeriodPositivity
import MumfordUpstream.QuaternionCompactPeriodMarkedTransport

/-! An arithmetic comparison at a reference curve gives the original
marked auxiliary Hodge period on a certified compact member. -/

namespace Mumford.QuaternionHodgeStructure

open CategoryTheory Module Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable (b : CoverType) {E : Type} [Field E] [NumberField E] [Algebra ℚ E]
variable [NumberField.IsCMField E]

private abbrev K := PrimitiveDeckField b

variable [Algebra (K b) E] [IsScalarTower ℚ (K b) E] [FiniteDimensional (K b) E]
variable (m : MarkedPeriod E) (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev Aux := hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem
private abbrev T := scalarEndomorphism (K b) (primitiveDeckRoot b) (U := E × E)
private abbrev V (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range

/-- A single native Hermitian comparison suffices to realize the
original marked period on the certified branch family. -/
theorem exists_certified_marked_auxiliary_period_of_reference_isometry
    (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (hOrient : ∀ σ : Emb E, m.orient σ = true ↔
      σ (algebraMap (K b) E (primitiveDeckRoot b)) = ζ⁻¹)
    (p₀ : IncidenceIndex → ℂ) (hp₀ : Function.Injective p₀)
    (e₀ : (E × E) ≃ₗ[K b] V b ζ hζ p₀ hp₀) (c₀ : ℚ) (hc₀ : c₀ ≠ 0)
    (he₀ : ∀ x y, compactPrimitiveHermitian b p₀ hp₀ ζ hζ (e₀ x) (e₀ y) =
      algebraMap ℚ (K b) c₀ * markedAuxiliaryHermitian b m x y)
    (restriction : PeriodBranchRestriction := none) :
    ∃ (a : Fin 3 → ℂ) (lambda : ℂ) (x : Fin 5 → ℂ),
      let t := fixedBranchSlice a lambda x
      ∃ hq : Function.Injective t.points, restriction.certifies t ∧
        ∃ (e : (E × E) ≃ₗ[K b] V b ζ hζ t.points hq) (c : ℚ),
          c ≠ 0 ∧ (∀ u v, compactPrimitiveHermitian b t.points hq ζ hζ (e u) (e v) =
            algebraMap ℚ (K b) c * markedAuxiliaryHermitian b m u v) ∧
          ((Aux m).holomorphic ⊓ Mumford.weightOneCharacter (T b) ζ⁻¹).map
            ((e.restrictScalars ℚ).toLinearMap.baseChange ℂ) =
            compactPrimitiveMarkedHolomorphicLine b t.points hq ζ hζ := by
  obtain ⟨a,l,x₀,hp,hOrb⟩ :=
    exists_certified_compact_period_of_positive_native_vector b ζ hζ hRoot restriction
  let p := (fixedBranchSlice a l x₀).points
  obtain ⟨u,hu⟩ := exists_compactPeriod_deckMarking b p p₀ hp hp₀
  obtain ⟨F,d,hd,_,hF,_,hD⟩ :=
    compactPrimitiveHermitian_scale_of_marking b hp hp₀ ζ hζ u (hu ζ hζ)
  let FK : V b ζ hζ p₀ hp₀ ≃ₗ[K b] V b ζ hζ p hp :=
    { toEquiv := F.toEquiv
      map_add' := F.map_add
      map_smul' := fun a x => (hF a x).symm }
  let e := e₀.trans FK
  let c := d*c₀
  have hc : c ≠ 0 := mul_ne_zero hd hc₀
  have hIso (x y : E × E) : compactPrimitiveHermitian b p hp ζ hζ (e x) (e y) =
      algebraMap ℚ (K b) c * markedAuxiliaryHermitian b m x y := by
    change compactPrimitiveHermitian b p hp ζ hζ (F (e₀ x)) (F (e₀ y)) = _
    rw [hD,he₀,map_mul,mul_assoc]
  have hRank : finrank (K b) (V b ζ hζ p hp) = 6 :=
    compactPrimitiveDeck_finrank_six_all b p hp ζ hRoot
  let : FiniteDimensional (K b) (V b ζ hζ p hp) := Module.finite_of_finrank_pos (by rw [hRank]; decide)
  let f := Module.finBasisOfFinrankEq (K b) (V b ζ hζ p hp) hRank
  obtain ⟨hv,hPos⟩ := markedAuxiliaryPeriodVector_compact_positive b m p hp ζ hζ e hRoot hOrient f c hc hIso
  obtain ⟨s,hq,hCert,g,α,U,hα,hαP,hαE,hOne,hg,hU,w,hw,hwMatch⟩ := hOrb _ hv hPos
  let t := fixedBranchSlice a l (x₀+s)
  let e' := e.trans U
  have hIso' (x y : E × E) : compactPrimitiveHermitian b p hp ζ hζ (e' x) (e' y) =
      algebraMap ℚ (K b) c * markedAuxiliaryHermitian b m x y :=
    (hU (e x) (e y)).trans (hIso x y)
  have hComp : ((e'.restrictScalars ℚ).toLinearMap.baseChange ℂ) =
      (U.toLinearMap.restrictScalars ℚ).baseChange ℂ ∘ₗ ((e.restrictScalars ℚ).toLinearMap.baseChange ℂ) := by
    exact LinearMap.baseChange_comp ((e.restrictScalars ℚ).toLinearMap) (U.toLinearMap.restrictScalars ℚ)
  obtain ⟨G,C,hC,hG,hLine⟩ := markedAuxiliaryPeriod_transport_from_reference b hp hq ζ hζ m
    hRoot hOrient g hg α hα hαP hαE hOne e' c hc hIso' w hw (by
      rw [hComp,LinearMap.comp_apply]
      exact hwMatch)
  exact ⟨a,l,x₀+s,hq,hCert,G,C,hC,hG,hLine⟩

#print axioms exists_certified_marked_auxiliary_period_of_reference_isometry

end

end Mumford.QuaternionHodgeStructure
