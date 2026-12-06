import MumfordUpstream.NativeHolomorphicGlobalTopPullback
import MumfordUpstream.AdditiveHolomorphicCochainPullback
import MumfordUpstream.AdditiveGlobalCochainTopReadout
import MumfordUpstream.AdditiveHolomorphicGlobalCocycle
import MumfordUpstream.AdditiveHolomorphicGlobalTopSection

/-! The additive global cocycle read from a holomorphic form is
natural under its actual holomorphic pullback. -/

namespace MumfordUpstream.NativeHolomorphicSheafPullback

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open MumfordUpstream.LastTermHypercohomologyPushforward MumfordUpstream.ZariskiLowDegreeLeray
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Manifold ContDiff

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3700000
set_option maxRecDepth 12000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Γ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
private abbrev σ (X : TopCat.{0}) := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) Ab isTerminalTop

local instance additiveCocyclePullbackSections (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance additiveCocyclePullbackPush {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive :=
  ⟨by intros; rfl⟩
local instance additiveCocyclePullbackInjective {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (P f).PreservesInjectiveObjects := sheafPushforward_preservesInjectiveObjects f
local instance additiveCocyclePullbackDerived : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance additiveCocyclePullbackSheaf (X : TopCat.{0}) : HasDerivedCategory.{1} (X.Sheaf Ab) :=
  HasDerivedCategory.standard _

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MetrizableSpace M] [MetrizableSpace N]
  [StronglyLocallyContractibleSpace M] [StronglyLocallyContractibleSpace N]
  (f : M → N) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)

private abbrev X := TopCat.of M
private abbrev Y := TopCat.of N
private abbrev j := holomorphicTopHom f hf
private abbrev Wₘ := ((Γ (X (M := M))).mapCochainComplexPlus.obj (additiveHolomorphicPlus (X (M := M)) E)).obj
private abbrev Wₙ := ((Γ (Y (N := N))).mapCochainComplexPlus.obj (additiveHolomorphicPlus (Y (N := N)) F)).obj
private abbrev readM (q : ℕ) := additiveHolomorphicDegreeRead (M := M) (E := E) q
private abbrev readN (q : ℕ) := additiveHolomorphicDegreeRead (M := N) (E := F) q

local instance nativePullbackPush : (P (j f hf)).Additive := additiveCocyclePullbackPush _
local instance nativePullbackInjective : (P (j f hf)).PreservesInjectiveObjects := additiveCocyclePullbackInjective _
local instance nativeGlobalSourceSections : (Γ (Y (N := N))).Additive := additiveCocyclePullbackSections _
local instance nativeGlobalTargetSections : (Γ (X (M := M))).Additive := additiveCocyclePullbackSections _
local instance nativeGlobalSourceDerived : HasDerivedCategory.{1} (TopCat.Sheaf Ab (Y (N := N))) :=
  HasDerivedCategory.standard _
local instance nativeGlobalTargetDerived : HasDerivedCategory.{1} (TopCat.Sheaf Ab (X (M := M))) :=
  HasDerivedCategory.standard _

def additiveHolomorphicGlobalPullback :=
  globalCochainAlongPushforward (P (j f hf)) (Γ (Y (N := N))) (Γ (X (M := M)))
    (sheafPushforwardGlobalSectionsIso (j f hf)) (additiveHolomorphicDirectPullback f hf)

private theorem readGlobalHolomorphicCocycle
    (T : TopCat.{0}) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [ChartedSpace V T] [IsManifold 𝓘(ℂ, V) ∞ T]
    [FiniteDimensional ℝ V] [MetrizableSpace T] [StronglyLocallyContractibleSpace T]
    (q : ℕ) (z : Representatives.cochainCocycles (Holomorphic.DeRhamComplex.complex V T) q) :
    let K := ((Γ T).mapCochainComplexPlus.obj (additiveHolomorphicPlus T V)).obj
    let e := additiveHolomorphicDegreeRead (E := V) (M := (T : Type)) q
    ((σ T).hom.app _) ((Γ T).map e.hom (K.iCycles (q : ℤ) (additiveGlobalHolomorphicCocycle T V q z))) =
      (MumfordUpstream.CanonicalHolomorphicBettiRealization.holomorphicSheafSections T V).f q z.val := by
  dsimp only
  rw [additiveGlobalHolomorphicCocycle_section]
  exact holomorphicGlobalAdditiveCochainSections_top T V q z.val

theorem additiveHolomorphicGlobalPullback_cocycle (q : ℕ)
    (z : Representatives.cochainCocycles (Holomorphic.DeRhamComplex.complex F N) q) :
    cyclesMap (additiveHolomorphicGlobalPullback f hf).hom (q : ℤ)
        (additiveGlobalHolomorphicCocycle (Y (N := N)) F q z) =
      additiveGlobalHolomorphicCocycle (X (M := M)) E q
        (RepresentativesNaturality.cochainCocycleMap
          (Holomorphic.HolomorphicPullback.pullbackCochainMap f hf) q z) := by
  let X₀ := X (M := M)
  let Y₀ := Y (N := N)
  let p := j f hf
  let K := Wₙ (F := F) (N := N)
  let L := Wₘ (E := E) (M := M)
  let d := additiveHolomorphicGlobalPullback f hf
  let x := additiveGlobalHolomorphicCocycle Y₀ F q z
  let z' := RepresentativesNaturality.cochainCocycleMap
    (Holomorphic.HolomorphicPullback.pullbackCochainMap f hf) q z
  let y := additiveGlobalHolomorphicCocycle X₀ E q z'
  let a := readN (F := F) (N := N) q
  let b := readM (E := E) (M := M) q
  let r := (complexSheafUnderlying Y₀).map ((holomorphicSheafDirectPullback f hf).f q)
  let s := (Γ X₀).map b.hom ≫ (σ X₀).hom.app _
  letI : IsIso ((Γ X₀).map b.hom) := (Γ X₀).map_isIso b.hom
  letI : IsIso s := inferInstanceAs (IsIso ((Γ X₀).map b.hom ≫ (σ X₀).hom.app _))
  apply (AddCommGrpCat.mono_iff_injective (L.iCycles (q : ℤ))).mp inferInstance
  apply (AddCommGrpCat.mono_iff_injective s).mp inferInstance
  change s (L.iCycles (q : ℤ) (cyclesMap d.hom (q : ℤ) x)) = s (L.iCycles (q : ℤ) y)
  have hc := ConcreteCategory.congr_hom (cyclesMap_i d.hom (q : ℤ)) x
  change L.iCycles (q : ℤ) (cyclesMap d.hom (q : ℤ) x) = d.hom.f (q : ℤ) (K.iCycles (q : ℤ) x) at hc
  rw [hc]
  have h₀ := additiveHolomorphicDirectPullback_f_read f hf q
  have h₁ : (additiveHolomorphicDirectPullback f hf).hom.f (q : ℤ) ≫ (P p).map b.hom = a.hom ≫ r := by
    apply (cancel_epi a.inv).mp
    rw [← Category.assoc a.inv a.hom r, a.inv_hom_id, Category.id_comp]
    exact h₀
  have hread := globalCochainAlongPushforward_topReadout p (additiveHolomorphicDirectPullback f hf)
    (q : ℤ) b.hom a.hom r h₁ (K.iCycles (q : ℤ) x)
  refine hread.trans ?_
  have hn := readGlobalHolomorphicCocycle Y₀ F q z
  have hm := readGlobalHolomorphicCocycle X₀ E q z'
  rw [hn]
  exact (holomorphicSheafDirectPullback_top f hf q z.val).trans hm.symm

private abbrev H (q : ℕ) := DerivedCategory.Plus.homologyFunctor Ab (q : ℤ)
private abbrev Q := DerivedCategory.Plus.Q (C := Ab)
private abbrev zClass {T : TopCat.{0}} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [ChartedSpace G T] [IsManifold 𝓘(ℂ, G) ∞ T]
    (q : ℕ) (z : Representatives.cochainCocycles (Holomorphic.DeRhamComplex.complex G T) q) :=
  Representatives.cochainClass (Holomorphic.DeRhamComplex.complex G T) q z
private abbrev zPull (q : ℕ) (z : Representatives.cochainCocycles (Holomorphic.DeRhamComplex.complex F N) q) :=
  RepresentativesNaturality.cochainCocycleMap (Holomorphic.HolomorphicPullback.pullbackCochainMap f hf) q z

theorem additiveHolomorphicGlobalPullback_ordinaryClass (q : ℕ)
    (z : Representatives.cochainCocycles (Holomorphic.DeRhamComplex.complex F N) q) :
    (H q).map (Q.map (additiveHolomorphicGlobalPullback f hf))
        (holomorphicClassToAdditiveOrdinarySections (Y (N := N)) F q (zClass q z)) =
      holomorphicClassToAdditiveOrdinarySections (X (M := M)) E q (zClass q (zPull f hf q z)) := by
  let X₀ := X (M := M)
  let Y₀ := Y (N := N)
  let K := Wₙ (F := F) (N := N)
  let L := Wₘ (E := E) (M := M)
  let g := additiveHolomorphicGlobalPullback f hf
  let eK := (DerivedCategory.homologyFunctorFactors Ab (q : ℤ)).app K
  let eL := (DerivedCategory.homologyFunctorFactors Ab (q : ℤ)).app L
  let a := additiveGlobalHolomorphicCocycle Y₀ F q z
  let b := additiveGlobalHolomorphicCocycle X₀ E q (zPull f hf q z)
  let x := holomorphicClassToAdditiveOrdinarySections Y₀ F q (zClass q z)
  let y := holomorphicClassToAdditiveOrdinarySections X₀ E q (zClass q (zPull f hf q z))
  have hn : (H q).map (Q.map g) ≫ eL.hom = eK.hom ≫ homologyMap g.hom (q : ℤ) :=
    (DerivedCategory.homologyFunctorFactors Ab (q : ℤ)).hom.naturality g.hom
  have ha : K.homologyπ (q : ℤ) a = eK.hom x := additiveGlobalHolomorphicCocycle_class Y₀ F q z
  have hb : L.homologyπ (q : ℤ) b = eL.hom y :=
    additiveGlobalHolomorphicCocycle_class X₀ E q (zPull f hf q z)
  have hc : cyclesMap g.hom (q : ℤ) a = b := additiveHolomorphicGlobalPullback_cocycle f hf q z
  change (H q).map (Q.map g) x = y
  apply (AddCommGrpCat.mono_iff_injective eL.hom).mp inferInstance
  refine (ConcreteCategory.congr_hom hn x).trans ?_
  change homologyMap g.hom (q : ℤ) (eK.hom x) = eL.hom y
  rw [← ha,← hb,← hc]
  exact ConcreteCategory.congr_hom (homologyπ_naturality g.hom (q : ℤ)) a

def additiveHolomorphicHypercohomologyPullback (q : ℕ) :=
  hypercohomologyAlongPushforward (P (j f hf)) (Γ (Y (N := N))) (Γ (X (M := M)))
    (sheafPushforwardGlobalSectionsIso (j f hf)) (q : ℤ) (additiveHolomorphicDirectPullback f hf)

private abbrev unitAt (T : TopCat.{0}) (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [ChartedSpace G T] [IsManifold 𝓘(ℂ, G) ∞ T]
    (q : ℕ) :=
  (H q).map ((Γ T).rightDerivedFunctorPlusUnit.app (additiveHolomorphicPlus T G))

theorem additiveHolomorphicHypercohomologyPullback_Betti (q : ℕ)
    (z : Representatives.cochainCocycles (Holomorphic.DeRhamComplex.complex F N) q) :
    (additiveHolomorphicBettiIso (X (M := M)) E q).hom
      (additiveHolomorphicHypercohomologyPullback f hf q
        (unitAt (Y (N := N)) F q (holomorphicClassToAdditiveOrdinarySections (Y (N := N)) F q (zClass q z)))) =
      Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (j f hf) q
        ((additiveHolomorphicBettiIso (Y (N := N)) F q).hom
          (unitAt (Y (N := N)) F q (holomorphicClassToAdditiveOrdinarySections (Y (N := N)) F q (zClass q z)))) := by
  let X₀ := X (M := M)
  let Y₀ := Y (N := N)
  let u := unitAt Y₀ F q
  let v := unitAt X₀ E q
  let g := additiveHolomorphicGlobalPullback f hf
  let h := additiveHolomorphicHypercohomologyPullback f hf q
  let x := holomorphicClassToAdditiveOrdinarySections Y₀ F q (zClass q z)
  let y := holomorphicClassToAdditiveOrdinarySections X₀ E q (zClass q (zPull f hf q z))
  let p := j f hf
  let β₀ := (additiveHolomorphicBettiIso Y₀ F q).hom
  let β₁ := (additiveHolomorphicBettiIso X₀ E q).hom
  have hh : u ≫ h = (H q).map (Q.map g) ≫ v :=
    (hypercohomologyAlongPushforward_unit (P p) (Γ Y₀) (Γ X₀)
      (sheafPushforwardGlobalSectionsIso p) (q : ℤ) (additiveHolomorphicDirectPullback f hf)).trans
        ((H q).map_comp _ _)
  have hg := ConcreteCategory.congr_hom hh x
  change h (u x) = v ((H q).map (Q.map g) x) at hg
  have hxy : (H q).map (Q.map g) x = y := additiveHolomorphicGlobalPullback_ordinaryClass f hf q z
  change β₁ (h (u x)) = _
  rw [hg,hxy]
  have ha := ConcreteCategory.congr_hom (holomorphicClassToAdditiveOrdinarySections_Betti Y₀ F q) (zClass q z)
  have hb := ConcreteCategory.congr_hom (holomorphicClassToAdditiveOrdinarySections_Betti X₀ E q)
    (zClass q (zPull f hf q z))
  change β₀ (u x) = _ at ha
  change β₁ (v y) = _ at hb
  exact hb.trans ((MumfordUpstream.HolomorphicBettiIntegration.holomorphicCocycleToBetti_pullback f hf q z).trans
    (congrArg (Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) p q) ha.symm))

#print axioms additiveHolomorphicGlobalPullback_cocycle
#print axioms additiveHolomorphicHypercohomologyPullback_Betti

end
end MumfordUpstream.NativeHolomorphicSheafPullback
