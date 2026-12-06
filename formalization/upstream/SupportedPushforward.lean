import MumfordUpstream.BettiPushforward
import MumfordUpstream.GeometricConiveau
import OAI.AlgebraicTopology.Duality.Poincare.CanonicalCapNaturality
import OAI.AlgebraicGeometry.Cycles.Functoriality.SupportFields
import OAI.AlgebraicGeometry.Cycles.Functoriality.Support
import OAI.AlgebraicGeometry.Foundations.Scheme.SupportDimensionDrop

/-! # Coniveau of a map with image in a closed support

The restriction of a pushforward to the complement is tested by the actual
compactly supported classes of that open manifold.
-/

namespace Mumford.Coniveau

open CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem extension_has_relative_lift {T : TopCat.{0}} [T2Space T]
    (U : Opens T) (n : ℕ)
    (b : compactSupportedCohomology (ModuleCat.of ℚ ℚ) (TopCat.of U) n) :
    ∃ (K : Compacts U) (c : relativeSingularCohomology (ModuleCat.of ℚ ℚ) T (openSupportImage U K : Set T)ᶜ n),
      compactSupportedCohomologyForget (ModuleCat.of ℚ ℚ) T n (compactSupportOpenExtension U n b) =
        relativeCohomologyInclusion (ModuleCat.of ℚ ℚ) T (openSupportImage U K : Set T)ᶜ n c := by
  let M := ModuleCat.of ℚ ℚ
  obtain ⟨K, c, rfl⟩ := CompactSupportColimit.compactSupportedCohomology_exists_stage M (TopCat.of U) n b
  have he := ConcreteCategory.congr_hom (compactSupportCohomologyι_openExtension U K n) c
  change compactSupportOpenExtension U n (compactSupportCohomologyι M (TopCat.of U) K n c) =
    compactSupportCohomologyι M T (openSupportImage U K) n ((compactSupportOpenStageIso U K n).inv c) at he
  rw [he]
  have hi := ConcreteCategory.congr_hom (compactSupportCohomologyι_forget M T (openSupportImage U K) n)
    ((compactSupportOpenStageIso U K n).inv c)
  change compactSupportedCohomologyForget M T n
      (compactSupportCohomologyι M T (openSupportImage U K) n ((compactSupportOpenStageIso U K n).inv c)) =
    relativeCohomologyInclusion M T (openSupportImage U K : Set T)ᶜ n ((compactSupportOpenStageIso U K n).inv c) at hi
  exact ⟨K, (compactSupportOpenStageIso U K n).inv c, hi⟩

private theorem pullback_extension_eq_zero {S T : TopCat.{0}} [T2Space T]
    (f : S ⟶ T) (U : Opens T) (hf : ∀ x, f x ∉ U) (n : ℕ)
    (b : compactSupportedCohomology (ModuleCat.of ℚ ℚ) (TopCat.of U) n) :
    Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) f n
      (compactSupportedCohomologyForget (ModuleCat.of ℚ ℚ) T n (compactSupportOpenExtension U n b)) = 0 := by
  let M := ModuleCat.of ℚ ℚ
  obtain ⟨K, c, h⟩ := extension_has_relative_lift U n b
  rw [h]
  let B := (openSupportImage U K : Set T)ᶜ
  have hB (x : S) : f x ∈ B := fun hx => hf x (openSupportImage_subset U K hx)
  let fB : S ⟶ TopCat.of B := TopCat.ofHom ⟨fun x => ⟨f x, hB x⟩, f.hom.continuous.subtype_mk hB⟩
  have hfac : fB ≫ subspaceInclusion T B = f := by
    ext x
    rfl
  rw [← hfac, Functor.singularCohomologyPullback_comp, ConcreteCategory.comp_apply]
  have hzero := ConcreteCategory.congr_hom (relativeCohomologyInclusion_restriction M T B n) c
  change Functor.singularCohomologyPullback M (subspaceInclusion T B) n
    (relativeCohomologyInclusion M T B n c) = 0 at hzero
  rw [hzero, map_zero]

private theorem pushforward_support_by_open_tests {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (p q n : ℕ) (hX : p + n = 2 * X.complexDimension) (hY : q + n = 2 * Y.complexDimension)
    (U : Opens Y.analyticSpace) (a : X.rationalCohomology p)
    (hzero : ∀ b : compactSupportedCohomology (ModuleCat.of ℚ ℚ) (TopCat.of U) n,
      Mumford.Betti.pairing X p n hX a (Mumford.Betti.pullback f n
        (compactSupportedCohomologyForget (ModuleCat.of ℚ ℚ) (TopCat.of Y.analyticSpace) n
          (compactSupportOpenExtension U n b))) = 0) :
    Mumford.Betti.pushforward f p q n hX hY a ∈ supportedCohomology Y (U : Set Y.analyticSpace)ᶜ q := by
  let M := ModuleCat.of ℚ ℚ
  let T := TopCat.of Y.analyticSpace
  let a' := Mumford.Betti.pushforward f p q n hX hY a
  have hY' : n + q = 2 * Y.complexDimension := (Nat.add_comm n q).trans hY
  rw [supportedCohomology_eq_ker, compl_compl, LinearMap.mem_ker]
  change Functor.singularCohomologyPullback M (Opens.inclusion' (X := T) U) q a' = 0
  apply (UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) (TopCat.of U) q).injective
  apply LinearMap.ext
  intro y
  simp only [map_zero, LinearMap.zero_apply, UniversalCoefficient.singularUniversalCoefficientEquiv_apply]
  let PD := Manifold.complexManifoldPoincareDuality Y.complexDimension (M := U) n q hY'
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso PD.hom).surjective y
  let b' := compactSupportedCohomologyForget M T n (compactSupportOpenExtension U n b)
  have hcap := ConcreteCategory.congr_hom (CompactMeaning.compactSupportCap_eq_ordinaryCap
    Y.complexDimension (M := Y.analyticSpace) n q hY') (compactSupportOpenExtension U n b)
  change (Y.poincareDuality n q hY').hom b' =
    ComplexManifoldCap.complexManifoldCompactSupportCap Y.complexDimension (M := Y.analyticSpace)
      n q hY' (compactSupportOpenExtension U n b) at hcap
  have hopen := CanonicalCapNaturality.complexManifoldCompactSupportCap_open_apply
    Y.complexDimension U n q hY' b
  calc
    _ = Evaluation.singularEvaluation M T q a'
        (EvaluationNaturality.singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := T) U) q (PD.hom b)) :=
      EvaluationNaturality.singularEvaluation_naturality M (Opens.inclusion' (X := T) U) q a' (PD.hom b)
    _ = Mumford.Betti.pairing Y n q hY' b' a' := by
      unfold Mumford.Betti.pairing
      rw [hcap, hopen]
      rfl
    _ = (-1 : ℚ) ^ (n * q) • Mumford.Betti.pairing Y q n hY a' b' :=
      Mumford.Betti.pairing_graded_comm Y n q hY' hY b' a'
    _ = (-1 : ℚ) ^ (n * q) • Mumford.Betti.pairing X p n hX a (Mumford.Betti.pullback f n b') :=
      congrArg ((-1 : ℚ) ^ (n * q) • ·) (Mumford.Betti.pairing_pushforward f p q n hX hY a b')
    _ = 0 := by rw [show Mumford.Betti.pairing X p n hX a (Mumford.Betti.pullback f n b') = 0 from hzero b, smul_zero]

/-- Pushforward transports closed support in any complementary degrees
for an actual algebraic map. -/
theorem pushforward_transports_supportedCohomology_in_degree {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (p q n : ℕ) (hX : p + n = 2 * X.complexDimension) (hY : q + n = 2 * Y.complexDimension)
    {Z : Set X.analyticSpace} {S : Set Y.analyticSpace} (hZ : IsClosed Z) (hS : IsClosed S)
    (hf : Set.MapsTo (Mumford.Betti.pointsMap f) Z S)
    {a : X.rationalCohomology p} (ha : a ∈ supportedCohomology X Z p) :
    Mumford.Betti.pushforward f p q n hX hY a ∈ supportedCohomology Y S q := by
  let U : Opens Y.analyticSpace := ⟨Sᶜ, hS.isOpen_compl⟩
  have ht := pushforward_support_by_open_tests f p q n hX hY U a (by
    intro b
    let M := ModuleCat.of ℚ ℚ
    let b' := compactSupportedCohomologyForget M (TopCat.of Y.analyticSpace) n (compactSupportOpenExtension U n b)
    obtain ⟨K, c, he⟩ := extension_has_relative_lift (T := TopCat.of Y.analyticSpace) U n b
    let K' : Compacts Y.analyticSpace := openSupportImage (X := TopCat.of Y.analyticSpace) U K
    let W := (Mumford.Betti.pointsMap f) ⁻¹' (K' : Set Y.analyticSpace)
    have hw : IsClosed W := K'.isCompact.isClosed.preimage (Mumford.Betti.pointsMap f).hom.continuous
    have hb : b' ∈ supportedCohomology Y (K' : Set Y.analyticSpace) n := ⟨c, he.symm⟩
    have hpull := pullback_mem_supportedCohomology f (Set.Subset.rfl : W ⊆ W) n hb
    have hcup := cup_mem_supportedCohomology X hZ hw p n ha hpull
    have hd : Z ∩ W = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      (openSupportImage_subset (X := TopCat.of Y.analyticSpace) U K hx.2) (hf hx.1)
    rw [hd, supportedCohomology_empty, Submodule.mem_bot] at hcup
    change Mumford.Betti.pairing X p n hX a (Mumford.Betti.pullback f n b') = 0
    rw [Mumford.Betti.pairing_eq_evaluate_cup, hcup, map_zero, LinearMap.zero_apply])
  change Mumford.Betti.pushforward f p q n hX hY a ∈ supportedCohomology Y Sᶜᶜ q at ht
  simpa only [compl_compl] using ht

/-- Pushforward transports closed support to Betti degree five. -/
theorem pushforward_transports_supportedCohomology {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (p : ℕ) (hX : p + 5 = 2 * X.complexDimension) (hY : 5 + 5 = 2 * Y.complexDimension)
    {Z : Set X.analyticSpace} {S : Set Y.analyticSpace} (hZ : IsClosed Z) (hS : IsClosed S)
    (hf : Set.MapsTo (Mumford.Betti.pointsMap f) Z S)
    {a : X.rationalCohomology p} (ha : a ∈ supportedCohomology X Z p) :
    Mumford.Betti.pushforward f p 5 5 hX hY a ∈ supportedCohomology Y S 5 :=
  pushforward_transports_supportedCohomology_in_degree f p 5 5 hX hY hZ hS hf ha

/-- The Betti pushforward has support on a closed subset
containing the image of the source. -/
theorem pushforward_mem_supportedCohomology_in_degree {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (p q n : ℕ) (hX : p + n = 2 * X.complexDimension) (hY : q + n = 2 * Y.complexDimension)
    {S : Set Y.analyticSpace} (hS : IsClosed S) (hf : ∀ x, Mumford.Betti.pointsMap f x ∈ S)
    (a : X.rationalCohomology p) :
    Mumford.Betti.pushforward f p q n hX hY a ∈ supportedCohomology Y S q := by
  let U : Opens Y.analyticSpace := ⟨Sᶜ, hS.isOpen_compl⟩
  have ht := pushforward_support_by_open_tests f p q n hX hY U a (by
    intro b
    have hz := pullback_extension_eq_zero (Mumford.Betti.pointsMap f) U (fun x hx => hx (hf x)) n b
    change Mumford.Betti.pullback f n _ = 0 at hz
    simp [hz, Mumford.Betti.pairing])
  change Mumford.Betti.pushforward f p q n hX hY a ∈ supportedCohomology Y Sᶜᶜ q at ht
  simpa only [compl_compl] using ht

/-- Support of the Betti pushforward to degree five along an actual map. -/
theorem pushforward_mem_supportedCohomology {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (p : ℕ) (hX : p + 5 = 2 * X.complexDimension) (hY : 5 + 5 = 2 * Y.complexDimension)
    {S : Set Y.analyticSpace} (hS : IsClosed S) (hf : ∀ x, Mumford.Betti.pointsMap f x ∈ S)
    (a : X.rationalCohomology p) :
    Mumford.Betti.pushforward f p 5 5 hX hY a ∈ supportedCohomology Y S 5 :=
  pushforward_mem_supportedCohomology_in_degree f p 5 5 hX hY hS hf a

/-- An image in an algebraic support of codimension at least two gives
coniveau two, including the degree-three Gysin maps from fourfolds. -/
theorem pushforward_mem_coniveau_two {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (p : ℕ) (hX : p + 5 = 2 * X.complexDimension) (hY : 5 + 5 = 2 * Y.complexDimension)
    (Z : Support Y 2) (hf : ∀ x, Mumford.Betti.pointsMap f x ∈ Z.points) (a : X.rationalCohomology p) :
    Mumford.Betti.pushforward f p 5 5 hX hY a ∈ geometricConiveau Y 2 5 :=
  (le_iSup (fun Z : Support Y 2 => supportedCohomology Y Z.points 5) Z)
    (pushforward_mem_supportedCohomology f p hX hY Z.isClosed_points hf a)

private def imageComponent {X Y : Variety} (f : X.toOver ⟶ Y.toOver) {p : ℕ}
    (D : DimensionCycleSupport X p) :
    DimensionCycleSupport Y (dimensionCodimension Y (UnitCap.imageSupport f D)) :=
  ⟨UnitCap.imageSupport f D, rfl⟩

private def imageFactorization {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hf : AlgebraicGeometry.IsProper f.left) {p : ℕ}
    (D : DimensionCycleSupport X p) : D.toOver ⟶ (imageComponent f D).toOver :=
  Over.homMk (U := D.toOver) (V := (imageComponent f D).toOver)
    (SupportMap.Construction.supportImageMap f hf D)
    (SupportMap.Construction.supportImageMap_over f hf D)

private theorem imageFactorization_comm {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hf : AlgebraicGeometry.IsProper f.left) {p : ℕ} (D : DimensionCycleSupport X p) :
    imageFactorization f hf D ≫ (imageComponent f D).toAmbient = D.toAmbient ≫ f :=
  Over.OverMorphism.ext (SupportMap.Construction.supportImageMap_inclusion f hf D)

private theorem functor_mapsTo_range_of_square {A : Type*} [Category A] (F : A ⥤ TopCat.{0})
    {P Q S T : A} (f : P ⟶ Q) (g : S ⟶ T) (i : S ⟶ P) (j : T ⟶ Q)
    (h : g ≫ j = i ≫ f) : Set.MapsTo (F.map f) (Set.range (F.map i)) (Set.range (F.map j)) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨F.map g y, ?_⟩
  have hm : F.map g ≫ F.map j = F.map i ≫ F.map f :=
    (F.map_comp g j).symm.trans ((congrArg F.map h).trans (F.map_comp i f))
  exact ConcreteCategory.congr_hom hm y

private theorem mapsTo_image_component {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hf : AlgebraicGeometry.IsProper f.left) {p : ℕ} (D : DimensionCycleSupport X p) :
    Set.MapsTo (Mumford.Betti.pointsMap f) (Set.range D.analyticInclusion) (Set.range (imageComponent f D).analyticInclusion) := by
  let F := ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor
  exact functor_mapsTo_range_of_square F f (imageFactorization f hf D) D.toAmbient
    (imageComponent f D).toAmbient (imageFactorization_comm f hf D)

/-- If every component of a cycle misses the target generic point under
a proper map, its image lies in one algebraic support of positive codimension. -/
theorem exists_support_of_nondominant_cycle {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hf : AlgebraicGeometry.IsProper f.left) {p : ℕ} (z : RationalDimensionCycle X p)
    (h : ∀ D ∈ z.support, f.left D.genericPoint ≠ genericPoint Y.carrier) :
    ∃ Z : Support Y 1, ∀ D ∈ z.support, Set.MapsTo (Mumford.Betti.pointsMap f)
      (Set.range D.analyticInclusion) Z.points := by
  let _ : AlgebraicGeometry.IsProper Y.structureMap := Y.presentation.isProper
  let d := fun D : z.support => UnitCap.imageSupport f D.val
  let full := Cycles.Functoriality.Support.Construction.fullIrreducibleSupport Y
  have hlt (D : z.support) : d D < full := by
    apply lt_of_le_of_ne
    · exact Set.subset_univ _
    · intro e
      apply h D.val D.property
      have hg : IsGenericPoint (f.left D.val.genericPoint) Set.univ := by
        change closure ({f.left D.val.genericPoint} : Set Y.carrier) = Set.univ
        rw [← UnitCap.imageSupport_coe f D.val]
        exact congrArg (fun W : IrreducibleCloseds Y.carrier => (W : Set Y.carrier)) e
      exact hg.eq (genericPoint_spec Y.carrier)
  let Z : Support Y 1 :=
    { index := z.support
      codimension := fun D => dimensionCodimension Y (d D)
      codimension_ge := fun D => by
        have hdim := Foundations.Scheme.SupportDimensionDrop.supportTranscendenceDimension_lt_of_lt
          (d D) full Y.structureMap (hlt D)
        have hFull := supportDimension_add_dimensionCodimension Y full
        have hD := supportDimension_add_dimensionCodimension Y (d D)
        have hZero : dimensionCodimension Y full = 0 :=
          Cycles.Functoriality.Support.Construction.fullIrreducibleSupport_codimension Y
        omega
      component := fun D => imageComponent f D.val }
  refine ⟨Z, fun D hD w hw => ?_⟩
  exact Set.mem_iUnion.mpr ⟨⟨D,hD⟩, mapsTo_image_component f hf D hw⟩

#print axioms exists_support_of_nondominant_cycle

/-- Under a proper map the dimensions of the irreducible supports cannot
increase. This bounds the minimum codimension of their closed images. -/
def Support.properImage {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (hf : AlgebraicGeometry.IsProper f.left)
    {r s : ℕ} (Z : Support X r) (hs : s + X.complexDimension ≤ r + Y.complexDimension) : Support Y s where
  index := Z.index
  codimension := fun i => dimensionCodimension Y (UnitCap.imageSupport f (Z.component i))
  component := fun i => imageComponent f (Z.component i)
  codimension_ge := by
    intro i
    let D := Z.component i
    have hle := SupportFields.Construction.imageSupport_dimension_le f hf D
    have hD := D.dimension_add_codimension
    have hY := supportDimension_add_dimensionCodimension Y (UnitCap.imageSupport f D)
    have hr := Z.codimension_ge i
    rw [← X.complexDimension_eq_transcendenceDimension] at hD
    rw [← Y.complexDimension_eq_transcendenceDimension] at hY
    change s ≤ dimensionCodimension Y (UnitCap.imageSupport f D)
    omega

theorem Support.mapsTo_properImage {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hf : AlgebraicGeometry.IsProper f.left) {r s : ℕ} (Z : Support X r)
    (hs : s + X.complexDimension ≤ r + Y.complexDimension) :
    Set.MapsTo (Mumford.Betti.pointsMap f) Z.points (Support.properImage f hf Z hs).points := by
  intro x hx
  change x ∈ ⋃ i : Z.index, Set.range (Z.component i).analyticInclusion at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  change Mumford.Betti.pointsMap f x ∈ ⋃ i : Z.index, Set.range (imageComponent f (Z.component i)).analyticInclusion
  exact Set.mem_iUnion.mpr ⟨i, mapsTo_image_component f hf (Z.component i) hi⟩

/-- A proper map sends coniveau to the bound given by the difference of the
dimensions, in any degrees related by Poincaré duality. -/
theorem pushforward_preserves_geometricConiveau_in_degree {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hf : AlgebraicGeometry.IsProper f.left) (p q n : ℕ) (hX : p + n = 2 * X.complexDimension)
    (hY : q + n = 2 * Y.complexDimension) {r s : ℕ}
    (hs : s + X.complexDimension ≤ r + Y.complexDimension) {a : X.rationalCohomology p}
    (ha : a ∈ geometricConiveau X r p) :
    Mumford.Betti.pushforward f p q n hX hY a ∈ geometricConiveau Y s q := by
  obtain ⟨Z, hz⟩ := (mem_geometricConiveau_iff X r p a).mp ha
  have hZ : a ∈ supportedCohomology X Z.points p := by
    rw [supportedCohomology_eq_ker, LinearMap.mem_ker]
    exact hz
  let R := Support.properImage f hf Z hs
  have h := pushforward_transports_supportedCohomology_in_degree f p q n hX hY Z.isClosed_points R.isClosed_points
    (Support.mapsTo_properImage f hf Z hs) hZ
  exact (le_iSup (fun S : Support Y s => supportedCohomology Y S.points q) R) h

/-- Proper pushforward preserves the corresponding coniveau bound in
Betti degree five. -/
theorem pushforward_preserves_geometricConiveau {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hf : AlgebraicGeometry.IsProper f.left) (p : ℕ) (hX : p + 5 = 2 * X.complexDimension)
    (hY : 5 + 5 = 2 * Y.complexDimension) {r s : ℕ}
    (hs : s + X.complexDimension ≤ r + Y.complexDimension) {a : X.rationalCohomology p}
    (ha : a ∈ geometricConiveau X r p) :
    Mumford.Betti.pushforward f p 5 5 hX hY a ∈ geometricConiveau Y s 5 :=
  pushforward_preserves_geometricConiveau_in_degree f hf p 5 5 hX hY hs ha

#print axioms pushforward_mem_coniveau_two
#print axioms pushforward_transports_supportedCohomology
#print axioms pushforward_preserves_geometricConiveau
#print axioms pushforward_transports_supportedCohomology_in_degree
#print axioms pushforward_preserves_geometricConiveau_in_degree

end

end Mumford.Coniveau
