import MumfordUpstream.CubicAnalyticRelativeLaurent
import OAI.AlgebraicGeometry.Comparison.Betti.ProductHolomorphicAcyclicity

/-! # Holomorphic sections in a normalized relative projective frame -/

namespace MumfordUpstream.CubicAnalyticRelativeFrame

open TopologicalSpace Set
open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Comparison.Betti
open Laurent.SectorTo.Dolbeault
open CubicAnalyticRelativeLaurent

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev NormalizedIndex (p : I) := {j : I // j ≠ p}

def normalizedPunctures (s : Finset I) (p : I) : Finset (NormalizedIndex p) :=
  Finset.univ.filter (fun i => i.val ∈ s)

abbrev normalizedDomain (s : Finset I) (p : I) := laurentCoordinateDomain (normalizedPunctures s p)

def insertUnit (p : I) (y : NormalizedIndex p → ℂ) : I → ℂ :=
  fun j => if h : j = p then 1 else y ⟨j, h⟩

def normalizeFibre (fibres : Finset I) (p : I) (x : I → ℂ) : NormalizedIndex p → ℂ :=
  fun j => if j.val ∈ fibres then x j.val / x p else x j.val

private theorem insertUnit_mem (s : Finset I) (p : I)
    (y : NormalizedIndex p → ℂ) (hy : y ∈ normalizedDomain s p) :
    insertUnit p y ∈ laurentCoordinateDomain s := by
  apply (mem_laurentCoordinateDomain s _).mpr
  intro i hi
  by_cases h : i = p
  · simp [insertUnit, h]
  · have hj : (⟨i, h⟩ : NormalizedIndex p) ∈ normalizedPunctures s p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    simpa only [insertUnit, dif_neg h] using (mem_laurentCoordinateDomain (normalizedPunctures s p) y).mp hy _ hj

theorem normalizeFibre_mem (fibres s : Finset I) (p : I) (hp : p ∈ s)
    (x : I → ℂ) (hx : x ∈ laurentCoordinateDomain s) : normalizeFibre fibres p x ∈ normalizedDomain s p := by
  apply (mem_laurentCoordinateDomain (normalizedPunctures s p) _).mpr
  intro j hj
  have h := (mem_laurentCoordinateDomain s x).mp hx
  have q := h j.val (Finset.mem_filter.mp hj).2
  by_cases hf : j.val ∈ fibres
  · simpa only [normalizeFibre, ite_eq_left hf] using div_ne_zero q (h p hp)
  · simpa only [normalizeFibre, ite_eq_right hf] using q

private theorem insertUnit_differentiable (p : I) : Differentiable ℂ (insertUnit p) := by
  apply differentiable_pi.mpr
  intro i
  by_cases h : i = p
  · simpa only [insertUnit, dif_pos h] using differentiable_const (1 : ℂ)
  · simpa only [insertUnit, dif_neg h] using differentiable_apply (𝕜 := ℂ) (⟨i, h⟩ : NormalizedIndex p)

private theorem normalizeFibre_differentiableOn (fibres s : Finset I) (p : I) (hp : p ∈ s) :
    DifferentiableOn ℂ (normalizeFibre fibres p) (laurentCoordinateDomain s) := by
  apply differentiableOn_pi.mpr
  intro j
  by_cases h : j.val ∈ fibres
  · simp only [normalizeFibre, ite_eq_left h]
    have hj : DifferentiableOn ℂ (fun x : I → ℂ => x j.val) (laurentCoordinateDomain s) :=
      (differentiable_apply j.val).differentiableOn
    have hp' : DifferentiableOn ℂ (fun x : I → ℂ => x p) (laurentCoordinateDomain s) :=
      (differentiable_apply p).differentiableOn
    have hinv : DifferentiableOn ℂ (fun x : I → ℂ => (x p) ^ (-1 : ℤ)) (laurentCoordinateDomain s) :=
      hp'.zpow (Or.inl fun x hx => (mem_laurentCoordinateDomain s x).mp hx p hp)
    have hmul : DifferentiableOn ℂ (fun x : I → ℂ => x j.val * (x p) ^ (-1 : ℤ))
        (laurentCoordinateDomain s) := hj.mul hinv
    simpa only [zpow_neg, zpow_one, div_eq_mul_inv] using hmul
  · simp only [normalizeFibre, ite_eq_right h]
    exact (differentiable_apply j.val).differentiableOn

private theorem normalize_insertUnit (fibres : Finset I) (p : I) (y : NormalizedIndex p → ℂ) :
    normalizeFibre fibres p (insertUnit p y) = y := by
  funext j
  by_cases h : j.val ∈ fibres <;> simp [normalizeFibre, h, insertUnit, j.property]

private theorem normalize_scaling (fibres : Finset I) (p : I) (hp : p ∈ fibres)
    (x : I → ℂ) (c : ℂ) (hc : c ≠ 0) :
    normalizeFibre fibres p (fibreScale fibres c x) = normalizeFibre fibres p x := by
  funext j
  by_cases hf : j.val ∈ fibres
  · simp only [normalizeFibre, ite_eq_left hf, fibreScale, ite_eq_left hp]
    exact mul_div_mul_left _ _ hc
  · simp [normalizeFibre, fibreScale, hf]

private theorem fibreScale_insert_normalize (fibres : Finset I) (p : I) (hp : p ∈ fibres)
    (x : I → ℂ) (hx : x p ≠ 0) :
    fibreScale fibres (x p) (insertUnit p (normalizeFibre fibres p x)) = x := by
  funext j
  by_cases hj : j = p
  · subst j
    simp [fibreScale, hp, insertUnit]
  · by_cases hf : j ∈ fibres
    · simp only [fibreScale, ite_eq_left hf, insertUnit, dif_neg hj, normalizeFibre]
      rw [mul_comm, div_mul_cancel₀ _ hx]
    · simp [fibreScale, hf, insertUnit, hj, normalizeFibre]

abbrev Hol (U : Opens (I → ℂ)) := Holomorphic.FunctionPure.holomorphicFunctions U

private def normSection (fibres s : Finset I) (p : I) (d : ℤ)
    (f : relativeConeSections fibres s d) : Hol (normalizedDomain s p) :=
  PolynomialHolomorphicSections.AnalyticLocal.functionSectionOfDifferentiable (normalizedDomain s p)
    (fun y => Laurent.FiberVanishing.Dolbeault.holomorphicFunctionExtension (laurentCoordinateDomain s) f.val (insertUnit p y))
    ((Laurent.FiberVanishing.Dolbeault.holomorphicFunctionExtension_differentiable (laurentCoordinateDomain s) f.val).comp
      (insertUnit_differentiable p).differentiableOn (fun y hy => insertUnit_mem s p y hy))

private theorem normSection_apply (fibres s : Finset I) (p : I) (d : ℤ)
    (f : relativeConeSections fibres s d) (y : normalizedDomain s p) :
    (normSection fibres s p d f).val y = f.val.val ⟨insertUnit p y.val, insertUnit_mem s p _ y.property⟩ :=
  Holomorphic.CoefficientMem.openCoefficientExtension_apply _ f.val.val ⟨insertUnit p y.val, insertUnit_mem s p _ y.property⟩

private def extendSection (fibres s : Finset I) (p : I) (hp : p ∈ s) (d : ℤ)
    (f : Hol (normalizedDomain s p)) : Hol (laurentCoordinateDomain s) :=
  PolynomialHolomorphicSections.AnalyticLocal.functionSectionOfDifferentiable (laurentCoordinateDomain s)
    (fun x => x p ^ d * Laurent.FiberVanishing.Dolbeault.holomorphicFunctionExtension _ f (normalizeFibre fibres p x))
    (((differentiable_apply p).differentiableOn.zpow (Or.inl (fun x hx => (mem_laurentCoordinateDomain s x).mp hx p hp))).mul
      ((Laurent.FiberVanishing.Dolbeault.holomorphicFunctionExtension_differentiable _ f).comp
        (normalizeFibre_differentiableOn fibres s p hp) (fun x hx => normalizeFibre_mem fibres s p hp x hx)))

private theorem extendSection_apply (fibres s : Finset I) (p : I) (hp : p ∈ s) (d : ℤ)
    (f : Hol (normalizedDomain s p)) (x : laurentCoordinateDomain s) :
    (extendSection fibres s p hp d f).val x =
      x.val p ^ d * f.val ⟨normalizeFibre fibres p x.val, normalizeFibre_mem fibres s p hp _ x.property⟩ :=
  congrArg (x.val p ^ d * ·) (Holomorphic.CoefficientMem.openCoefficientExtension_apply _ f.val
    ⟨normalizeFibre fibres p x.val, normalizeFibre_mem fibres s p hp _ x.property⟩)

private def extendConeSection (fibres s : Finset I) (p : I) (hf : p ∈ fibres) (hp : p ∈ s) (d : ℤ)
    (f : Hol (normalizedDomain s p)) : relativeConeSections fibres s d :=
  ⟨extendSection fibres s p hp d f, fun c hc x => by
    rw [extendSection_apply, extendSection_apply]
    have he := normalize_scaling fibres p hf x.val c hc
    let sx : laurentCoordinateDomain s := ⟨fibreScale fibres c x.val, fibreScale_mem fibres s c hc x.val x.property⟩
    have e :
        (⟨normalizeFibre fibres p sx.val, normalizeFibre_mem fibres s p hp _ sx.property⟩ : normalizedDomain s p) =
          ⟨normalizeFibre fibres p x.val, normalizeFibre_mem fibres s p hp _ x.property⟩ := Subtype.ext he
    have hf' := congrArg f.val e
    change sx.val p ^ d * f.val ⟨normalizeFibre fibres p sx.val, normalizeFibre_mem fibres s p hp _ sx.property⟩ =
      c ^ d * (x.val p ^ d * f.val ⟨normalizeFibre fibres p x.val, normalizeFibre_mem fibres s p hp _ x.property⟩)
    rw [hf']
    simp only [sx, fibreScale, ite_eq_left hf, mul_zpow, mul_assoc]⟩

/-- Actual holomorphic sections in a normalized projective chart are
equivalent to holomorphic cone sections of the prescribed fibre degree. -/
def relativeConeFrameEquiv (fibres s : Finset I) (p : I) (hf : p ∈ fibres) (hp : p ∈ s) (d : ℤ) :
    relativeConeSections fibres s d ≃ₗ[ℂ] Hol (normalizedDomain s p) where
  toFun := normSection fibres s p d
  invFun := extendConeSection fibres s p hf hp d
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (extendSection fibres s p hp d (normSection fibres s p d f)).val x = f.val.val x
    rw [extendSection_apply, normSection_apply]
    let y : normalizedDomain s p := ⟨normalizeFibre fibres p x.val, normalizeFibre_mem fibres s p hp _ x.property⟩
    let v : laurentCoordinateDomain s := ⟨insertUnit p y.val, insertUnit_mem s p _ y.property⟩
    have hx := (mem_laurentCoordinateDomain s x.val).mp x.property p hp
    exact (f.property (x.val p) hx v).symm.trans
      (congrArg f.val.val (Subtype.ext (fibreScale_insert_normalize fibres p hf x.val hx)))
  right_inv f := by
    apply Subtype.ext
    funext y
    rw [normSection_apply]
    change (extendSection fibres s p hp d f).val _ = _
    rw [extendSection_apply]
    have e : (⟨normalizeFibre fibres p (insertUnit p y.val),
      normalizeFibre_mem fibres s p hp _ (insertUnit_mem s p _ y.property)⟩ : normalizedDomain s p) = y :=
        Subtype.ext (normalize_insertUnit fibres p y.val)
    rw [e]
    simp [insertUnit]
  map_add' f g := by
    apply Subtype.ext
    funext y
    change (normSection fibres s p d (f + g)).val y =
      (normSection fibres s p d f).val y + (normSection fibres s p d g).val y
    simp only [normSection_apply]
    rfl

  map_smul' c f := by
    apply Subtype.ext
    funext y
    change (normSection fibres s p d (c • f)).val y = c • (normSection fibres s p d f).val y
    simp only [normSection_apply]
    rfl

theorem relativeConeFrameEquiv_symm_apply (fibres s : Finset I) (p : I) (hf : p ∈ fibres) (hp : p ∈ s) (d : ℤ)
    (f : Hol (normalizedDomain s p)) (x : laurentCoordinateDomain s) :
    ((relativeConeFrameEquiv fibres s p hf hp d).symm f).val.val x =
      x.val p ^ d * f.val ⟨normalizeFibre fibres p x.val, normalizeFibre_mem fibres s p hp _ x.property⟩ :=
  extendSection_apply fibres s p hp d f x

theorem relativeConeFrame_change (fibres s : Finset I) (p q : I)
    (hpf : p ∈ fibres) (hps : p ∈ s) (hqf : q ∈ fibres) (hqs : q ∈ s) (d : ℤ)
    (f : relativeConeSections fibres s d) (y : normalizedDomain s p) :
    (relativeConeFrameEquiv fibres s p hpf hps d f).val y =
      (insertUnit p y.val q) ^ d *
        (relativeConeFrameEquiv fibres s q hqf hqs d f).val
          ⟨normalizeFibre fibres q (insertUnit p y.val),
            normalizeFibre_mem fibres s q hqs _ (insertUnit_mem s p _ y.property)⟩ := by
  change (normSection fibres s p d f).val y = _
  rw [normSection_apply]
  let x : laurentCoordinateDomain s := ⟨insertUnit p y.val, insertUnit_mem s p _ y.property⟩
  have e := congrArg (fun g : relativeConeSections fibres s d => g.val.val x)
    ((relativeConeFrameEquiv fibres s q hqf hqs d).symm_apply_apply f).symm
  change f.val.val x = (extendSection fibres s q hqs d (normSection fibres s q d f)).val x at e
  rw [extendSection_apply] at e
  exact e

open ProductCoordinateHigherElimination.Dolbeault in
private theorem laurentCoordinateDomain_eq_coordinateLineProduct (s : Finset I) :
    laurentCoordinateDomain s = coordinateLineProduct (fun j => decide (j ∈ s)) := by
  unfold laurentCoordinateDomain coordinateLineProduct
  congr 1
  funext j
  by_cases hj : j ∈ s <;> simp [laurentCoordinateOpens, hj, PuncturedParametricDbar.Dolbeault.cauchyCoordinateOpen]

/-- The holomorphic function sheaf on a normalized chart intersection is
acyclic in positive degrees. -/
theorem normalized_holomorphicFunctionSheaf_acyclic (s : Finset I) (p : I) (n : ℕ) :
    Subsingleton (Sheaf.H.{0} (DivisorClass.Chern.Holomorphic.Sheaves.holomorphicFunctionSheaf
      (NormalizedIndex p → ℂ) (normalizedDomain s p)) (n + 1)) := by
  unfold normalizedDomain
  rw [laurentCoordinateDomain_eq_coordinateLineProduct]
  exact ProductHolomorphicAcyclicity.Dolbeault.product_holomorphicFunctionSheaf_cohomology_vanish
    (fun j => decide (j ∈ normalizedPunctures s p)) n

#print axioms relativeConeFrameEquiv
#print axioms relativeConeFrame_change
#print axioms normalized_holomorphicFunctionSheaf_acyclic

end

end MumfordUpstream.CubicAnalyticRelativeFrame
