import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-! # Truncation of a concrete bounded-below cochain complex in the derived category -/

namespace MumfordUpstream.CochainTruncationCompatibility

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D]

private abbrev q := DerivedCategory.Plus.Q (C := D)
private abbrev t := DerivedCategory.Plus.TStructure.t (C := D)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor D n

private theorem truncGTπ_map_isIso (K : DerivedCategory.Plus D) (m n : ℤ) (hn : m < n) :
    IsIso ((H n).map ((t.truncGTπ m).app K)) := by
  let T := (t.triangleLEGT m).obj K
  let e := t.triangleLEGT_distinguished m K
  let : T.obj₁.IsLE m := inferInstanceAs (((t.truncLE m).obj K).IsLE m)
  have z : IsZero ((H n).obj T.obj₁) := DerivedCategory.Plus.isZero_homology_of_isLE T.obj₁ m n hn
  have z' : IsZero ((H (n + 1)).obj T.obj₁) :=
    DerivedCategory.Plus.isZero_homology_of_isLE T.obj₁ m (n + 1) (by omega)
  have : Mono ((H n).map T.mor₂) := ((H n).map_distinguished_exact T e).mono_g (z.eq_of_src _ _)
  have : Epi ((H n).map T.mor₂) := ((H 0).homologySequence_exact₃ T e n (n + 1) rfl).epi_f (z'.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((H n).map T.mor₂)

/-- The good upper cochain truncation, as an object of bounded-below complexes. -/
def cochainAbove (K : CochainComplex.Plus D) (n : ℤ) : CochainComplex.Plus D :=
  ⟨K.obj.truncGE n, ⟨n, inferInstance⟩⟩

/-- The actual cochain projection to the good upper truncation. -/
def cochainAboveπ (K : CochainComplex.Plus D) (n : ℤ) : K ⟶ cochainAbove K n := ⟨K.obj.πTruncGE n⟩

private instance cochainAbove_isGE (K : CochainComplex.Plus D) (n : ℤ) :
    ((q (D := D)).obj (cochainAbove K n)).IsGE n := by
  apply (DerivedCategory.Plus.isGE_ι_obj_iff _ _).1
  change ((DerivedCategory.Q (C := D)).obj (K.obj.truncGE n)).IsGE n
  infer_instance

private abbrev cmp (K : CochainComplex.Plus D) (n : ℤ) :=
  t.descTruncGT ((q (D := D)).map (cochainAboveπ K n)) (n - 1) n (by omega)

private theorem cmp_fac (K : CochainComplex.Plus D) (n : ℤ) :
    (t.truncGTπ (n - 1)).app ((q (D := D)).obj K) ≫ cmp K n = (q (D := D)).map (cochainAboveπ K n) :=
  t.π_descTruncGT _ _ _ _

private theorem cmp_isIso (K : CochainComplex.Plus D) (n : ℤ) : IsIso (cmp K n) := by
  apply (DerivedCategory.Plus.isIso_iff _).2
  intro i
  let f := (t.truncGTπ (n - 1)).app ((q (D := D)).obj K)
  let g := cmp K n
  by_cases hi : n ≤ i
  · have hg : QuasiIsoAt (K.obj.πTruncGE n) i := K.obj.quasiIsoAt_πTruncGE n i hi
    let p := (DerivedCategory.homologyFunctorFactors D i).app K.obj
    let r := (DerivedCategory.homologyFunctorFactors D i).app (cochainAbove K n).obj
    have hnat : (H i).map ((q (D := D)).map (cochainAboveπ K n)) ≫ r.hom =
        p.hom ≫ homologyMap (K.obj.πTruncGE n) i :=
      (DerivedCategory.homologyFunctorFactors D i).hom.naturality (K.obj.πTruncGE n)
    have : IsIso (homologyMap (K.obj.πTruncGE n) i) := (quasiIsoAt_iff_isIso_homologyMap _ _).mp hg
    have : IsIso ((H i).map ((q (D := D)).map (cochainAboveπ K n)) ≫ r.hom) := hnat ▸ inferInstance
    have : IsIso ((H i).map ((q (D := D)).map (cochainAboveπ K n))) := IsIso.of_isIso_comp_right _ r.hom
    have : IsIso ((H i).map f) := truncGTπ_map_isIso ((q (D := D)).obj K) (n - 1) i (by omega)
    have hc : (H i).map f ≫ (H i).map g = (H i).map ((q (D := D)).map (cochainAboveπ K n)) :=
      ((H i).map_comp f g).symm.trans (congrArg (H i).map (cmp_fac K n))
    have : IsIso ((H i).map f ≫ (H i).map g) := hc ▸ inferInstance
    exact IsIso.of_isIso_comp_left ((H i).map f) ((H i).map g)
  · have h₁ : ((t.truncGT (n - 1)).obj ((q (D := D)).obj K)).IsGE n :=
      t.isGE_truncGT_obj _ (n - 1) n (by omega)
    have z₁ := DerivedCategory.Plus.isZero_homology_of_isGE ((t.truncGT (n - 1)).obj ((q (D := D)).obj K)) n i (by omega)
    have z₂ := DerivedCategory.Plus.isZero_homology_of_isGE ((q (D := D)).obj (cochainAbove K n)) n i (by omega)
    let e := z₁.iso z₂
    have he : (H i).map g = e.hom := z₁.eq_of_src _ _
    change IsIso ((H i).map g)
    rw [he]
    infer_instance

/-- The derived truncation is computed by the actual good cochain truncation. -/
def cochainAboveIso (K : CochainComplex.Plus D) (n : ℤ) :
    (t.truncGT (n - 1)).obj ((q (D := D)).obj K) ≅ (q (D := D)).obj (cochainAbove K n) :=
  @asIso _ _ _ _ (cmp K n) (cmp_isIso K n)

/-- The comparison preserves the canonical projection to the upper truncation. -/
theorem cochainAboveIso_fac (K : CochainComplex.Plus D) (n : ℤ) :
    (t.truncGTπ (n - 1)).app ((q (D := D)).obj K) ≫ (cochainAboveIso K n).hom =
      (q (D := D)).map (cochainAboveπ K n) := cmp_fac K n

#print axioms cochainAboveIso_fac

end

end MumfordUpstream.CochainTruncationCompatibility
