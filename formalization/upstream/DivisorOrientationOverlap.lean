import OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeCochainHomotopy
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The local divisor class is unchanged by a nonvanishing complex factor -/

namespace MumfordUpstream.DivisorOrientationOverlap

open CategoryTheory Opposite Set Topology TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeCochainHomotopy.Cohomology

noncomputable section

private abbrev punctured := ({0} : Set ℂ)ᶜ
private abbrev Q := ModuleCat.of ℚ ℚ

private theorem punctured_pathConnected : IsPathConnected punctured :=
  isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)

private theorem lineFactor_ne_zero (t : unitInterval) {c w : ℂ} (hClose : ‖w - c‖ < ‖c‖) :
    c + ((t.val : ℝ) : ℂ) * (w - c) ≠ 0 := by
  intro h₀
  have hEq : ((t.val : ℝ) : ℂ) * (w - c) = -c := eq_neg_of_add_eq_zero_right h₀
  have ht : ‖((t.val : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg t.property.1]
    exact t.property.2
  have hle : ‖((t.val : ℝ) : ℂ) * (w - c)‖ ≤ ‖w - c‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  rw [hEq, norm_neg] at hle
  exact (not_lt_of_ge hle) hClose

/-- Multiplying the local equation by a continuous scalar-valued factor. -/
def mulEquation {X : TopCat.{0}} (g f : X ⟶ TopCat.of ℂ) : X ⟶ TopCat.of ℂ :=
  TopCat.ofHom ⟨fun x => g x * f x, g.hom.continuous.mul f.hom.continuous⟩

private def constEquation (X : TopCat.{0}) (c : ℂ) : X ⟶ TopCat.of ℂ :=
  TopCat.ofHom ⟨fun _ => c, continuous_const⟩

private theorem mulEquation_mapsTo {X : TopCat.{0}} {A : Set X} {g f : X ⟶ TopCat.of ℂ}
    (hg : ∀ x, g x ≠ 0) (hf : MapsTo f A punctured) : MapsTo (mulEquation g f) A punctured := by
  intro x hx
  exact mul_ne_zero (hg x) (hf hx)

/-- Multiplying by a nonzero factor close to a fixed nonzero constant gives the same
pullback on the actual relative cohomology of the complement pair. -/
theorem relativeCohomologyMap_mul_close_factor {X : TopCat.{0}} (A : Set X)
    (f g f' : X ⟶ TopCat.of ℂ) (hf : MapsTo f A punctured) (hf' : MapsTo f' A punctured)
    (hMul : ∀ x, f' x = g x * f x)
    (c : ℂ) (hc : c ≠ 0) (hClose : ∀ x, ‖g x - c‖ < ‖c‖) (n : ℕ) :
    relativeSingularCohomologyMap Q f hf n = relativeSingularCohomologyMap Q f' hf' n := by
  obtain ⟨p, hp⟩ := punctured_pathConnected.joinedIn 1 (show (1 : ℂ) ∈ punctured from one_ne_zero)
    c (show c ∈ punctured from hc)
  let a := mulEquation (constEquation X c) f
  let H₁ : TopCat.Homotopy f a := {
    toFun z := p z.1 * f z.2
    continuous_toFun := (p.continuous.comp continuous_fst).mul (f.hom.continuous.comp continuous_snd)
    map_zero_left x := by change p 0 * f x = f x; rw [p.source, one_mul]
    map_one_left x := by change p 1 * f x = c * f x; rw [p.target] }
  let H₂ : TopCat.Homotopy a f' := {
    toFun z := (c + ((z.1.val : ℝ) : ℂ) * (g z.2 - c)) * f z.2
    continuous_toFun := by fun_prop
    map_zero_left x := by change (c + (0 : ℂ) * (g x - c)) * f x = c * f x; simp
    map_one_left x := by
      change (c + (1 : ℂ) * (g x - c)) * f x = f' x
      rw [hMul]
      ring }
  let ha : MapsTo a A punctured := mulEquation_mapsTo (fun _ => hc) hf
  have e₁ := relativeSingularCohomologyMap_eq_of_homotopy Q hf ha H₁
    (fun t _ hx => mul_ne_zero (hp t) (hf hx)) n
  have e₂ := relativeSingularCohomologyMap_eq_of_homotopy Q ha hf' H₂
    (fun t x hx => mul_ne_zero (lineFactor_ne_zero t (hClose x)) (hf hx)) n
  exact e₁.trans e₂

private abbrev relativeP (X : TopCat.{0}) (S : Set X) (n : ℕ) := relativeCohomologyPresheaf Q X Sᶜ n

/-- The class on an actual open set obtained by pulling back a class from the
complex normal line and punctured line. -/
def divisorEquationClass {X : TopCat.{0}} (S : Set X) (W : Opens X) (n : ℕ)
    (f : TopCat.of W ⟶ TopCat.of ℂ) (hf : MapsTo f (relativeOpenSubspace Sᶜ W) punctured)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) : (relativeP X S n).obj (op W) :=
  relativeSingularCohomologyMap Q f hf n α

theorem divisorEquationClass_congr {X : TopCat.{0}} (S : Set X) (W : Opens X) (n : ℕ)
    {f g : TopCat.of W ⟶ TopCat.of ℂ} (h : f = g)
    (hf : MapsTo f (relativeOpenSubspace Sᶜ W) punctured)
    (hg : MapsTo g (relativeOpenSubspace Sᶜ W) punctured)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) :
    divisorEquationClass S W n f hf α = divisorEquationClass S W n g hg α := by
  subst g
  rfl

/-- Local equation classes restrict via the actual inclusion of pairs. -/
theorem divisorEquationClass_restrict {X : TopCat.{0}} (S : Set X) {V W : Opens X} (h : V ≤ W) (n : ℕ)
    (f : TopCat.of W ⟶ TopCat.of ℂ) (hf : MapsTo f (relativeOpenSubspace Sᶜ W) punctured)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) :
    (relativeP X S n).map (homOfLE h).op (divisorEquationClass S W n f hf α) =
      divisorEquationClass S V n ((Opens.toTopCat X).map (homOfLE h) ≫ f) (fun _ hy => hf hy) α := by
  exact ConcreteCategory.congr_hom
    (relativeSingularCohomologyMap_comp Q ((Opens.toTopCat X).map (homOfLE h)) f
      (fun _ hx => hx) hf n) α

set_option backward.isDefEq.respectTransparency false in
/-- Multiplying a local equation by a continuous factor that is nonzero at the
specified point gives the same relative cohomology germ. -/
theorem divisorEquationGerm_eq_of_factor {X : TopCat.{0}} (S : Set X) (W : Opens X) (n : ℕ)
    (x : X) (hx : x ∈ W) (f g f' : TopCat.of W ⟶ TopCat.of ℂ)
    (hf : MapsTo f (relativeOpenSubspace Sᶜ W) punctured)
    (hf' : MapsTo f' (relativeOpenSubspace Sᶜ W) punctured)
    (hMul : ∀ w, f' w = g w * f w) (hg : g ⟨x, hx⟩ ≠ 0)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) :
    (relativeP X S n).germ W x hx (divisorEquationClass S W n f hf α) =
      (relativeP X S n).germ W x hx (divisorEquationClass S W n f' hf' α) := by
  let c := g ⟨x, hx⟩
  let B : Set W := g ⁻¹' Metric.ball c ‖c‖
  let V : Opens X := ⟨Subtype.val '' B, W.isOpenEmbedding.isOpenMap _
    (Metric.isOpen_ball.preimage g.hom.continuous)⟩
  have hVW : V ≤ W := by rintro _ ⟨w, _, rfl⟩; exact w.property
  have hB : (⟨x, hx⟩ : W) ∈ B := by
    change c ∈ Metric.ball c ‖c‖
    exact Metric.mem_ball_self (norm_pos_iff.mpr hg)
  have hxV : x ∈ V := ⟨⟨x, hx⟩, hB, rfl⟩
  let i := (Opens.toTopCat X).map (homOfLE hVW)
  have hClose (v : V) : ‖g (i v) - c‖ < ‖c‖ := by
    obtain ⟨w, hw, he⟩ := v.property
    have hi : i v = w := Subtype.ext he.symm
    rw [hi]
    change dist (g w : ℂ) c < ‖c‖ at hw
    exact (dist_eq_norm (g w : ℂ) c) ▸ hw
  have hEq := relativeCohomologyMap_mul_close_factor (relativeOpenSubspace Sᶜ V)
    (i ≫ f) (i ≫ g) (i ≫ f') (fun _ hy => hf hy) (fun _ hy => hf' hy) (fun v => hMul (i v))
    c hg hClose n
  rw [← (relativeP X S n).germ_res_apply (homOfLE hVW) x hxV,
    ← (relativeP X S n).germ_res_apply (homOfLE hVW) x hxV,
    divisorEquationClass_restrict, divisorEquationClass_restrict]
  exact congrArg ((relativeP X S n).germ V x hxV) (ConcreteCategory.congr_hom hEq α)

set_option backward.isDefEq.respectTransparency false in
/-- Two distinct neighborhoods give the same germ when their restrictions to a
common neighborhood differ by a continuous factor nonzero at the point. -/
theorem divisorEquationGerm_eq_of_overlap {X : TopCat.{0}} (S : Set X) {U V W : Opens X}
    (hu : W ≤ U) (hv : W ≤ V) (n : ℕ)
    (x : X) (hx : x ∈ W) (f : TopCat.of U ⟶ TopCat.of ℂ) (f' : TopCat.of V ⟶ TopCat.of ℂ)
    (g : TopCat.of W ⟶ TopCat.of ℂ)
    (hf : MapsTo f (relativeOpenSubspace Sᶜ U) punctured)
    (hf' : MapsTo f' (relativeOpenSubspace Sᶜ V) punctured)
    (hMul : ∀ w : W, f' ⟨w.val, hv w.property⟩ = g w * f ⟨w.val, hu w.property⟩)
    (hg : g ⟨x, hx⟩ ≠ 0)
    (α : relativeSingularCohomology Q (TopCat.of ℂ) punctured n) :
    (relativeP X S n).germ U x (hu hx) (divisorEquationClass S U n f hf α) =
      (relativeP X S n).germ V x (hv hx) (divisorEquationClass S V n f' hf' α) := by
  let i := (Opens.toTopCat X).map (homOfLE hu)
  let i' := (Opens.toTopCat X).map (homOfLE hv)
  rw [← (relativeP X S n).germ_res_apply (homOfLE hu) x hx,
    ← (relativeP X S n).germ_res_apply (homOfLE hv) x hx,
    divisorEquationClass_restrict, divisorEquationClass_restrict]
  exact divisorEquationGerm_eq_of_factor S W n x hx (i ≫ f) g (i' ≫ f')
    (fun _ hy => hf hy) (fun _ hy => hf' hy) hMul hg α

#print axioms divisorEquationGerm_eq_of_overlap

end

end MumfordUpstream.DivisorOrientationOverlap
