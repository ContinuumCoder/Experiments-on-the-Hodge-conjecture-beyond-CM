import MumfordUpstream.CubicRelativePointSigns
import MumfordUpstream.RelativeBettiCoefficientExtension
import MumfordUpstream.RelativeCochainCoefficientExtension

/-! # Scalar extension of the actual two relative cohomology germs -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Opposite Set
open MumfordUpstream.CubicRelativePointSigns MumfordUpstream.CubicDivisorLocalOrientation
open MumfordUpstream.CubicRelativePurity
open MumfordUpstream.RelativeBettiCoefficientExtension
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev X := ambientTop
private abbrev O : Set X := ambientComplement
private def P (K : Type) [Field K] (n : ℕ) : X.Presheaf (ModuleCat.{0} K) :=
  relativeCohomologyPresheaf (ModuleCat.of K K) X O n
private def top (K : Type) [Field K] (n : ℕ) : (P K n).obj (op ⊤) ≅
    relativeSingularCohomology (ModuleCat.of K K) X O n :=
  relativeCohomologyPresheafTopIso (ModuleCat.of K K) X O n
private def rawGerm (K : Type) [Field K] (i : Fin 2) (n : ℕ) :
    relativeSingularCohomology (ModuleCat.of K K) X O n ⟶ (P K n).stalk (compactWitnessAmbientSingularPoint i) :=
  (top K n).inv ≫ (P K n).germ ⊤ (compactWitnessAmbientSingularPoint i) (by trivial)

/-- The point germ with complex coefficients is taken from the actual
relative singular-cohomology presheaf, so its value can be computed by restriction to small opens. -/
abbrev compactRelativeComplexPointGerm (i : Fin 2) (n : ℕ) := rawGerm ℂ i n

private theorem rawRationalGerm_zero (i : Fin 2) (n : ℕ)
    (x : relativeSingularCohomology (ModuleCat.of ℚ ℚ) X O n)
    (hx : compactRelativePointGerm i n x = 0) : rawGerm ℚ i n x = 0 := by
  let s := compactWitnessAmbientSingularPoint i
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) s
  let a := (divisorSheafificationUnit n)
  have h := TopCat.Presheaf.stalkFunctor_map_germ_apply (⊤ : Opens X) s (by trivial) a ((top ℚ n).inv x)
  change F.map a (rawGerm ℚ i n x) = compactRelativePointGerm i n x at h
  let : IsIso (F.map a) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso s (ModuleCat.{0} ℚ) (P ℚ n)
  apply (ConcreteCategory.bijective_of_isIso (F.map a)).injective
  rw [h, hx, map_zero]

private theorem coefficient_presheaf_restrict (n : ℕ) {V W : Opens X} (j : V ⟶ W)
    (x : ℂ ⊗[ℚ] (P ℚ n).obj (op W)) :
    (P ℂ n).map j.op (relativeCohomologyCoefficientMap ℂ (TopCat.of W) (relativeOpenSubspace O W) n x) =
    relativeCohomologyCoefficientMap ℂ (TopCat.of V) (relativeOpenSubspace O V) n
      (((P ℚ n).map j.op).hom.baseChange ℂ x) :=
  relativeCohomologyCoefficientMap_naturality ℂ ((Opens.toTopCat X).map j) (fun _ hx => hx) n x

private theorem coefficient_presheaf_top (n : ℕ)
    (x : ℂ ⊗[ℚ] relativeSingularCohomology (ModuleCat.of ℚ ℚ) X O n) :
    (top ℂ n).inv (relativeCohomologyCoefficientMap ℂ X O n x) =
    relativeCohomologyCoefficientMap ℂ (TopCat.of (⊤ : Opens X)) (relativeOpenSubspace O ⊤) n
      ((top ℚ n).inv.hom.baseChange ℂ x) :=
  relativeCohomologyCoefficientMap_naturality ℂ (Opens.inclusionTopIso X).hom (fun _ hx => hx) n x

private theorem germ_zero_has_zero_restriction {Y : TopCat.{0}} {K : Type} [Field K]
    (F : Y.Presheaf (ModuleCat.{0} K)) (s : Y) (t : F.obj (op ⊤))
    (h : F.germ ⊤ s (by trivial) t = 0) :
    ∃ (V : Opens Y) (_ : s ∈ V) (f : V ⟶ ⊤), F.map f.op t = 0 := by
  have h' : F.germ ⊤ s (by trivial) t = F.germ ⊤ s (by trivial) 0 := h.trans (map_zero _).symm
  obtain ⟨V, hV, f, g, hfg⟩ := F.germ_eq s (by trivial) (by trivial) t 0 h'
  exact ⟨V, hV, f, hfg.trans (map_zero _)⟩

private theorem germ_zero_of_zero_restriction {Y : TopCat.{0}} {K : Type} [Field K]
    (F : Y.Presheaf (ModuleCat.{0} K)) (s : Y) (t : F.obj (op ⊤))
    {V : Opens Y} (hV : s ∈ V) (f : V ⟶ ⊤) (h : F.map f.op t = 0) :
    F.germ ⊤ s (by trivial) t = 0 := by
  exact (F.germ_res_apply f s hV t).symm.trans ((congrArg (F.germ V s hV) h).trans (map_zero _))

theorem rationalGerm_zero_neighborhood (i : Fin 2) (n : ℕ)
    (x : relativeSingularCohomology (ModuleCat.of ℚ ℚ) X O n)
    (hx : compactRelativePointGerm i n x = 0) : ∃ (V : Opens X) (_ : compactWitnessAmbientSingularPoint i ∈ V)
      (f : V ⟶ ⊤), (P ℚ n).map f.op ((top ℚ n).inv x) = 0 := by
  let s := compactWitnessAmbientSingularPoint i
  let t := (top ℚ n).inv x
  have h : (P ℚ n).germ ⊤ s (by trivial) t = 0 := rawRationalGerm_zero i n x hx
  exact germ_zero_has_zero_restriction (Y := X) (K := ℚ) (P ℚ n) s t h

private theorem complexRestrict_tmul_zero (n : ℕ) {V : Opens X} (f : V ⟶ ⊤) (a : ℂ)
    (x : relativeSingularCohomology (ModuleCat.of ℚ ℚ) X O n)
    (hz : (P ℚ n).map f.op ((top ℚ n).inv x) = 0) :
    (P ℂ n).map f.op ((top ℂ n).inv (relativeCohomologyCoefficientMap ℂ X O n (a ⊗ₜ[ℚ] x))) = 0 := by
  let t := (top ℚ n).inv x
  let k (W : Opens X) := relativeCohomologyCoefficientMap ℂ (TopCat.of W) (relativeOpenSubspace O W) n
  have hw : (top ℂ n).inv (relativeCohomologyCoefficientMap ℂ X O n (a ⊗ₜ[ℚ] x)) = k ⊤ (a ⊗ₜ[ℚ] t) :=
    coefficient_presheaf_top n (a ⊗ₜ[ℚ] x)
  have he : (P ℂ n).map f.op (k ⊤ (a ⊗ₜ[ℚ] t)) = k V (a ⊗ₜ[ℚ] (P ℚ n).map f.op t) :=
    coefficient_presheaf_restrict n f (a ⊗ₜ[ℚ] t)
  calc
    _ = (P ℂ n).map f.op (k ⊤ (a ⊗ₜ[ℚ] t)) := congrArg ((P ℂ n).map f.op) hw
    _ = k V (a ⊗ₜ[ℚ] (P ℚ n).map f.op t) := he
    _ = 0 := by rw [show (P ℚ n).map f.op t = 0 from hz, TensorProduct.tmul_zero, map_zero]

private theorem complexGerm_tmul_zero (i : Fin 2) (n : ℕ) (a : ℂ)
    (x : relativeSingularCohomology (ModuleCat.of ℚ ℚ) X O n)
    (hx : compactRelativePointGerm i n x = 0) :
    compactRelativeComplexPointGerm i n (relativeCohomologyCoefficientMap ℂ X O n (a ⊗ₜ[ℚ] x)) = 0 := by
  obtain ⟨V, hV, f, h⟩ := rationalGerm_zero_neighborhood i n x hx
  let s := compactWitnessAmbientSingularPoint i
  let w := (top ℂ n).inv (relativeCohomologyCoefficientMap ℂ X O n (a ⊗ₜ[ℚ] x))
  have hfw : (P ℂ n).map f.op w = 0 := complexRestrict_tmul_zero n f a x h
  exact germ_zero_of_zero_restriction (Y := X) (K := ℂ) (P ℂ n) s w hV f hfw

/-- Extension of scalars of the rational relative germ kernel has zero
in both genuine complex relative stalks. -/
theorem compactRelativeComplexPointGerm_zero_of_scalarExtension (i : Fin 2)
    (V : Submodule ℚ (relativeSingularCohomology (ModuleCat.of ℚ ℚ) X O 6))
    (hV : ∀ v ∈ V, compactRelativePointGerm i 6 v = 0)
    (v : ℂ ⊗[ℚ] V) :
    compactRelativeComplexPointGerm i 6 (relativeCohomologyCoefficientMap ℂ X O 6
      (V.subtype.baseChange ℂ v)) = 0 := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw, add_zero]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul]
    exact complexGerm_tmul_zero i 6 a x.val (hV x.val x.property)

/-- The same point-germ vanishing holds for scalar extension through the
literal relative cochain inclusion. -/
theorem compactRelativeComplexPointGerm_zero_of_cochainExtension (i : Fin 2)
    (V : Submodule ℚ (relativeSingularCohomology (ModuleCat.of ℚ ℚ) X O 6))
    (hV : ∀ v ∈ V, compactRelativePointGerm i 6 v = 0)
    (v : ℂ ⊗[ℚ] V) :
    compactRelativeComplexPointGerm i 6 (relativeCochainCoefficientExtension X O 6
      (V.subtype.baseChange ℂ v)) = 0 := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add,hv,hw,add_zero]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul]
    obtain ⟨W,hW,f,hf⟩ := rationalGerm_zero_neighborhood i 6 x.val (hV x.val x.property)
    let s := compactWitnessAmbientSingularPoint i
    let z := (top ℂ 6).inv (relativeCochainCoefficientExtension X O 6 (a ⊗ₜ[ℚ] x.val))
    apply germ_zero_of_zero_restriction (Y := X) (K := ℂ) (P ℂ 6) s z hW f
    have ht : z = relativeCochainCoefficientExtension (TopCat.of (⊤ : Opens X))
        (relativeOpenSubspace O ⊤) 6 (a ⊗ₜ[ℚ] (top ℚ 6).inv x.val) := by
      have h := relativeCochainCoefficientExtension_pullback (Opens.inclusionTopIso X).hom
        (U := relativeOpenSubspace O ⊤) (V := O) (fun _ hx => hx) 6 (a ⊗ₜ[ℚ] x.val)
      rw [LinearMap.baseChange_tmul] at h
      exact h
    have hG := relativeCochainCoefficientExtension_pullback ((Opens.toTopCat X).map f)
      (U := relativeOpenSubspace O W) (V := relativeOpenSubspace O ⊤) (fun _ hx => hx) 6
      (a ⊗ₜ[ℚ] (top ℚ 6).inv x.val)
    change (P ℂ 6).map f.op (relativeCochainCoefficientExtension _ _ 6
      (a ⊗ₜ[ℚ] (top ℚ 6).inv x.val)) =
        relativeCochainCoefficientExtension _ _ 6 (((P ℚ 6).map f.op).hom.baseChange ℂ
          (a ⊗ₜ[ℚ] (top ℚ 6).inv x.val)) at hG
    rw [ht,hG,LinearMap.baseChange_tmul,hf,TensorProduct.tmul_zero,map_zero]

#print axioms compactRelativeComplexPointGerm_zero_of_scalarExtension
#print axioms compactRelativeComplexPointGerm_zero_of_cochainExtension

end

end MumfordUpstream.CubicAmbientTopology
