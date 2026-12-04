import OAI.Algebra.Homology.MapExtend
import OAI.AlgebraicGeometry.ComplexMultiplication.HomologyFunctorCoherence
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Exact functors and extension commute on the actual cohomology
comparisons, including their orientations at each retained degree. -/

namespace MumfordUpstream.MapExtendHomologyCompatibility

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicGeometry.ComplexMultiplication.HomologyFunctorCoherence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (K : HomologicalComplex C c) (e : c.Embedding c') {n : ι} {m : ι'} (h : e.f n = m)

private abbrev L := (F.mapHomologicalComplex c).obj K
private abbrev T := (F.mapHomologicalComplex c').obj (K.extend e)
private abbrev U := (L F K).extend e
private abbrev t := (mapExtendCanonicalIso F K e).hom

theorem mapExtend_cycles :
    cyclesMap (t F K e) m ≫ ((L F K).extendCyclesIso e h).hom ≫ ((K.sc n).mapCyclesIso F).hom =
      (((K.extend e).sc m).mapCyclesIso F).hom ≫ F.map (K.extendCyclesIso e h).hom := by
  let k := K.extendXIso e h
  let l := (L F K).extendXIso e h
  let t₀ := (t F K e).f m
  let a := ((L F K).extendCyclesIso e h).hom
  let b := ((K.sc n).mapCyclesIso F).hom
  let y := (((K.extend e).sc m).mapCyclesIso F).hom
  let w := (K.extendCyclesIso e h).hom
  let i := F.map (K.iCycles n)
  have hb : b ≫ i = (L F K).iCycles n := ShortComplex.mapCyclesIso_hom_iCycles (K.sc n) F
  have hy : y ≫ F.map ((K.extend e).iCycles m) = (T F K e).iCycles m :=
    ShortComplex.mapCyclesIso_hom_iCycles ((K.extend e).sc m) F
  have hw : w ≫ K.iCycles n = (K.extend e).iCycles m ≫ k.hom := extendCyclesIso_hom_iCycles K e h
  have ha : a ≫ (L F K).iCycles n = (U F K e).iCycles m ≫ l.hom := extendCyclesIso_hom_iCycles (L F K) e h
  have ht : t₀ ≫ l.hom = F.map k.hom := by
    rw [show t₀ = F.map k.hom ≫ l.inv from mapExtendCanonicalIso_hom_f F K e h, Category.assoc, l.inv_hom_id]
    exact Category.comp_id _
  apply (cancel_mono i).mp
  change (cyclesMap (t F K e) m ≫ a ≫ b) ≫ i = (y ≫ F.map w) ≫ i
  simp only [Category.assoc, hb, ha]
  rw [← Category.assoc, cyclesMap_i, Category.assoc, ht, ← F.map_comp, hw, F.map_comp,
    ← Category.assoc y, hy]

/-- The actual map-extend comparison preserves each cohomology
class in its retained integer degree. -/
theorem mapExtend_homology :
    homologyMap (t F K e) m ≫ ((L F K).extendHomologyIso e h).hom ≫ ((K.sc n).mapHomologyIso F).hom =
      (((K.extend e).sc m).mapHomologyIso F).hom ≫ F.map (K.extendHomologyIso e h).hom := by
  let a := ((L F K).extendHomologyIso e h).hom
  let b := ((K.sc n).mapHomologyIso F).hom
  let w := (K.extendHomologyIso e h).hom
  let y := (((K.extend e).sc m).mapHomologyIso F).hom
  let α := ((L F K).extendCyclesIso e h).hom
  let β := ((K.sc n).mapCyclesIso F).hom
  let ω := (K.extendCyclesIso e h).hom
  let γ := (((K.extend e).sc m).mapCyclesIso F).hom
  let p := K.homologyπ n
  let ξ := (T F K e).homologyπ m
  have ha : (U F K e).homologyπ m ≫ a = α ≫ (L F K).homologyπ n := homologyπ_extendHomologyIso_hom (L F K) e h
  have hb : (L F K).homologyπ n ≫ b = β ≫ F.map p := homologyComparison_cycles (K.sc n) F
  have hw : (K.extend e).homologyπ m ≫ w = ω ≫ p := homologyπ_extendHomologyIso_hom K e h
  have hy : ξ ≫ y = γ ≫ F.map ((K.extend e).homologyπ m) := homologyComparison_cycles ((K.extend e).sc m) F
  apply (cancel_epi ξ).mp
  change ξ ≫ homologyMap (t F K e) m ≫ a ≫ b = ξ ≫ y ≫ F.map w
  rw [← Category.assoc ξ, homologyπ_naturality, Category.assoc, ← Category.assoc ((U F K e).homologyπ m),
    ha, Category.assoc, hb, ← Category.assoc ξ, hy, Category.assoc, ← F.map_comp, hw, F.map_comp]
  simp only [← Category.assoc]
  exact congrArg (· ≫ F.map p) (by simpa only [Category.assoc] using mapExtend_cycles F K e h)

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
theorem mapExtendCanonicalIso_composition {B : Type*} [Category* B] [Abelian B]
    (G : D ⥤ B) [G.Additive] :
    (G.mapHomologicalComplex c').map (t F K e) ≫ (mapExtendCanonicalIso G (L F K) e).hom =
      (mapExtendCanonicalIso (F ⋙ G) K e).hom := by
  apply HomologicalComplex.Hom.ext
  funext j
  change G.map (mapExtendCanonicalXIso F K (e.r j)).hom ≫ (mapExtendCanonicalXIso G (L F K) (e.r j)).hom =
    (mapExtendCanonicalXIso (F ⋙ G) K (e.r j)).hom
  cases e.r j with
  | none => exact (G.map_isZero (F.map_isZero (isZero_zero C))).eq_of_src _ _
  | some n => simp [mapExtendCanonicalXIso]

#print axioms mapExtend_homology
#print axioms mapExtendCanonicalIso_composition

end
end MumfordUpstream.MapExtendHomologyCompatibility
