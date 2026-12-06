import OAI.AlgebraicGeometry.SheafCohomology.Cech
import OAI.AlgebraicGeometry.SheafCohomology.Cech.TopZero

/-! # Descent of simple-pole acyclicity from the two base opens -/

namespace MumfordUpstream.CubicSimplePoleCech

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.AlgebraicGeometry.SheafCohomology

noncomputable section

universe u

private theorem sections_subsingleton_of_HZero {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (h : Subsingleton (AffineH.Projective.H (M.restrict U.ι) 0)) : Subsingleton Γ(M, U) := by
  let E := AffineH.Projective.hZeroEquivGlobalSections (M.restrict U.ι)
  let : Subsingleton (AffineH.Projective.H (M.restrict U.ι) 0) := h
  have h' : Subsingleton Γ(M, U.ι ''ᵁ ⊤) := ⟨fun a b => E.symm.injective (Subsingleton.elim _ _)⟩
  exact (congrArg (fun W : X.Opens => Subsingleton Γ(M, W)) U.ι_image_top).mp h'

set_option backward.isDefEq.respectTransparency false in
theorem sheafAcyclic_of_acyclicTupleIntersections {X : Scheme.{u}} (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) (hU : IsOpenCover U)
    (h : ∀ (p : ℕ) (i : Fin (p + 1) → ι) (n : ℕ),
      Subsingleton (AffineH.Projective.H (M.restrict (∏ᶜ fun k : Fin (p + 1) => U (i k)).ι) n))
    (n : ℕ) : Subsingleton (AffineH.Projective.H M n) := by
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let K := (cechComplexFunctor U).obj F.obj
  have hC (p : ℕ) : Subsingleton (K.X p) := by
    let E := Cech.Cochains.TopologicalSpace.cechCochainAddEquiv F.obj U p
    constructor
    intro a b
    apply E.injective
    funext i
    let W := ∏ᶜ fun k : Fin (p + 1) => U (i k)
    let : Subsingleton Γ(M, W) := sections_subsingleton_of_HZero M W (h p i 0)
    exact (Subsingleton.elim (α := Γ(M, W)) _ _)
  have hK : IsZero K := (IsZero.iff_id_eq_zero _).mpr (by
    apply HomologicalComplex.Hom.ext
    funext p
    exact (AddCommGrpCat.isZero_iff_subsingleton.mpr (hC p)).eq_of_src _ _)
  have hH (q : ℕ) : IsZero (K.homology q) := (HomologicalComplex.homologyFunctor _ (.up ℕ) q).map_isZero hK
  cases n with
  | zero =>
    let e := Cech.TopZero.TopCat.Sheaf.cechTopSectionsToHZero U F
    let : Mono e := Cech.TopZero.TopCat.Sheaf.cechTopSectionsToHZero_mono U F hU.iSup_eq_top
    let : Subsingleton (K.homology 0) := AddCommGrpCat.isZero_iff_subsingleton.mp (hH 0)
    let b := AffineH.Projective.hZeroEquivGlobalSections M
    exact ⟨fun a c => b.injective ((AddCommGrpCat.mono_iff_injective e).mp inferInstance (Subsingleton.elim _ _))⟩
  | succ n =>
    have hP : Cech.VerticalComparison.TopCat.Sheaf.CechIntersectionsAcyclic U F := by
      intro p i q
      change Subsingleton (AffineH.Projective.H (M.restrict (∏ᶜ fun k : Fin (p + 1) => U (i k)).ι) (q + 1))
      exact h p i (q + 1)
    let e := Cech.Comparison.TopCat.Sheaf.cechHomologySuccIsoOfAcyclicIntersections U F hU.iSup_eq_top hP n
    let : Subsingleton (K.homology (n + 1)) := AddCommGrpCat.isZero_iff_subsingleton.mp (hH (n + 1))
    exact ⟨fun a b => (ConcreteCategory.bijective_of_isIso e.inv).1 (Subsingleton.elim _ _)⟩

private def pairCover {X : Scheme.{u}} (U V : X.Opens) (j : ULift.{u, 0} Bool) : X.Opens :=
  if j.down then V else U

private theorem pairCover_covers {X : Scheme.{u}} (U V : X.Opens) (hUV : U ⊔ V = ⊤) :
    IsOpenCover (pairCover U V) := by
  refine IsOpenCover.mk (le_antisymm le_top ?_)
  rw [← hUV]
  exact sup_le (le_iSup (pairCover U V) ⟨false⟩) (le_iSup (pairCover U V) ⟨true⟩)

private theorem pairCover_intersection {X : Scheme.{u}} (U V : X.Opens)
    (p : ℕ) (i : Fin (p + 1) → ULift.{u, 0} Bool) :
    let W := ∏ᶜ fun k : Fin (p + 1) => pairCover U V (i k)
    W = U ∨ W = V ∨ W = U ⊓ V := by
  dsimp only
  rw [Cech.Cochains.TopologicalSpace.Opens.piObj_eq_iInf]
  by_cases hF : ∃ j, (i j).down = false
  · obtain ⟨j, hj⟩ := hF
    by_cases hT : ∃ k, (i k).down = true
    · obtain ⟨k, hk⟩ := hT
      right
      right
      apply le_antisymm
      · refine le_inf (iInf_le_of_le j ?_) (iInf_le_of_le k ?_) <;> simp [pairCover, hj, hk]
      · apply le_iInf
        intro l
        cases hh : (i l).down with
        | false => simpa only [pairCover, hh, Bool.false_eq_true, ite_false] using (inf_le_left : U ⊓ V ≤ U)
        | true => simpa only [pairCover, hh, ite_true] using (inf_le_right : U ⊓ V ≤ V)
    · left
      have hh (k : Fin (p + 1)) : (i k).down = false := by
        cases h : (i k).down with
        | false => rfl
        | true => exact False.elim (hT ⟨k, h⟩)
      simp [pairCover, hh]
  · right
    left
    have hh (k : Fin (p + 1)) : (i k).down = true := by
      cases h : (i k).down with
      | false => exact False.elim (hF ⟨k, h⟩)
      | true => rfl
    simp [pairCover, hh]

/-- Sheaf cohomology vanishes globally when it vanishes on the two
covering opens and their intersection, including degree zero on each. -/
theorem sheafAcyclic_of_twoOpens {X : Scheme.{u}} (M : X.Modules) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (hU : ∀ n, Subsingleton (AffineH.Projective.H (M.restrict U.ι) n))
    (hV : ∀ n, Subsingleton (AffineH.Projective.H (M.restrict V.ι) n))
    (hW : ∀ n, Subsingleton (AffineH.Projective.H (M.restrict (U ⊓ V).ι) n)) (n : ℕ) :
    Subsingleton (AffineH.Projective.H M n) := by
  apply sheafAcyclic_of_acyclicTupleIntersections M (pairCover U V) (pairCover_covers U V hUV) _ n
  intro p i q
  obtain h | h | h := pairCover_intersection U V p i
  · rw [h]; exact hU q
  · rw [h]; exact hV q
  · rw [h]; exact hW q

#print axioms sheafAcyclic_of_acyclicTupleIntersections
#print axioms sheafAcyclic_of_twoOpens

end

end MumfordUpstream.CubicSimplePoleCech
