import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.SchemeSmooth

/-! A smooth pullback over an integral finite-type base is integral when the fibres
over the rational points of an algebraically closed field are integral. -/

namespace MumfordUpstream.CurveRationalFibreIntegrality

open AlgebraicGeometry CategoryTheory Limits Set
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.SchemeSmooth.Construction.SchemeSmoothReduced

universe u

noncomputable section

variable {K : Type u} [Field K] {X S T : Scheme.{u}}

/-- Integrality of the actual fibres at the base field's rational points. -/
class IntegralRationalFibres (f : X ⟶ S) (s : S ⟶ Spec (.of K)) : Prop where
  isIntegral (x : Spec (.of K) ⟶ S) (hx : x ≫ s = 𝟙 _) : IsIntegral (pullback f x)

private theorem isIntegral_of_iso {A B : Scheme.{u}} (e : A ≅ B) (h : IsIntegral B) :
    IsIntegral A := by
  let : Nonempty A := ⟨e.inv (Classical.choice (inferInstanceAs (Nonempty B)))⟩
  exact isIntegral_of_isOpenImmersion e.hom

theorem integralRationalFibres_of_isPullback (f : X ⟶ S) (s : S ⟶ Spec (.of K))
    [IntegralRationalFibres f s] (g : T ⟶ S) {Y : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T}
    (h : IsPullback p q f g) : IntegralRationalFibres q (g ≫ s) := by
  refine ⟨fun x hx => ?_⟩
  let H := ((IsPullback.of_hasPullback q x).flip.paste_vert h.flip).flip
  have hF := IntegralRationalFibres.isIntegral (f := f) (s := s) (x ≫ g) (by simpa using hx)
  exact isIntegral_of_iso H.isoPullback hF

private theorem pullback_range_fst_point (f : X ⟶ S) (x : Spec (.of K) ⟶ S) :
    Set.range (pullback.fst f x) = f ⁻¹' {x (IsLocalRing.closedPoint K)} := by
  rw [Scheme.Pullback.range_fst]
  congr 1
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact Set.mem_singleton_iff.mpr (congrArg x (Subsingleton.elim _ _))
  · rintro hz
    exact ⟨IsLocalRing.closedPoint K, (Set.mem_singleton_iff.mp hz).symm⟩

private theorem exists_rationalPoint_in_open [IsAlgClosed K] (s : S ⟶ Spec (.of K))
    [LocallyOfFiniteType s] {U : Set S} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (x : Spec (.of K) ⟶ S), x ≫ s = 𝟙 _ ∧ x (IsLocalRing.closedPoint K) ∈ U := by
  let : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨p, hp, hpClosed⟩ := nonempty_inter_closedPoints hne hU.isLocallyClosed
  have hClosed : IsClosed {p} := hpClosed
  exact ⟨pointOfClosedPoint s p hClosed, pointOfClosedPoint_comp s p hClosed,
    (pointOfClosedPoint_apply s p hClosed (IsLocalRing.closedPoint K)).symm ▸ hp⟩

theorem irreducibleSpace_of_open_of_integralRationalFibres [IsAlgClosed K] (f : X ⟶ S)
    (s : S ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IrreducibleSpace S]
    [IntegralRationalFibres f s] (hf : IsOpenMap f) : IrreducibleSpace X := by
  obtain ⟨x, hx, _⟩ := exists_rationalPoint_in_open s (U := Set.univ) isOpen_univ Set.univ_nonempty
  let : IsIntegral (pullback f x) := IntegralRationalFibres.isIntegral x hx
  let : Nonempty X := ⟨pullback.fst f x (Classical.choice inferInstance)⟩
  apply (irreducibleSpace_def X).mpr
  change IsIrreducible (Set.univ : Set X)
  refine ⟨Set.univ_nonempty, ?_⟩
  intro U V hU hV hUne hVne
  rw [Set.univ_inter] at hUne hVne
  have hUV : (f '' U ∩ f '' V).Nonempty := by
    simpa only [Set.univ_inter] using
      (PreirreducibleSpace.isPreirreducible_univ (f '' U) (f '' V) (hf U hU) (hf V hV)
        (by simpa only [Set.univ_inter] using hUne.image f)
        (by simpa only [Set.univ_inter] using hVne.image f))
  obtain ⟨y, hy, hyU, hyV⟩ := exists_rationalPoint_in_open s ((hf U hU).inter (hf V hV)) hUV
  let p := pullback.fst f y
  have hpre (W : Set X) (hyW : y (IsLocalRing.closedPoint K) ∈ f '' W) :
      (Set.univ ∩ p ⁻¹' W).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := hyW
    have hzp : z ∈ Set.range p := (pullback_range_fst_point f y).symm ▸ hz'
    obtain ⟨w, rfl⟩ := hzp
    exact ⟨w, Set.mem_univ _, hz⟩
  let : IsIntegral (pullback f y) := IntegralRationalFibres.isIntegral y hy
  obtain ⟨w, _, hwU, hwV⟩ := PreirreducibleSpace.isPreirreducible_univ
    (p ⁻¹' U) (p ⁻¹' V) (hU.preimage p.continuous) (hV.preimage p.continuous)
    (hpre U hyU) (hpre V hyV)
  exact ⟨p w, Set.mem_univ _, hwU, hwV⟩

theorem smooth_pullback_isIntegral [IsAlgClosed K] (f : X ⟶ S) (s : S ⟶ Spec (.of K))
    (g : T ⟶ S) [Smooth f] [IntegralRationalFibres f s] [IsIntegral T]
    [LocallyOfFiniteType (g ≫ s)] : IsIntegral (pullback f g) := by
  let p := pullback.snd f g
  let : IntegralRationalFibres p (g ≫ s) :=
    integralRationalFibres_of_isPullback f s g (IsPullback.of_hasPullback f g)
  let : IrreducibleSpace (pullback f g : Scheme.{u}) :=
    irreducibleSpace_of_open_of_integralRationalFibres p (g ≫ s) p.isOpenMap
  let : GeometricallyReduced p := geometricallyReduced_of_smooth p
  let : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (g ≫ s)
  let : IsReduced (pullback f g) := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian p
  exact isIntegral_of_irreducibleSpace_of_isReduced _

#print axioms integralRationalFibres_of_isPullback
#print axioms smooth_pullback_isIntegral

end
end MumfordUpstream.CurveRationalFibreIntegrality
