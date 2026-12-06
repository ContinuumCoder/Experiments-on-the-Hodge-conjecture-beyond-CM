import MumfordUpstream.CartesianAffineRefinement
import MumfordUpstream.HigherDirectImageFaithfullyFlatLocal
import MumfordUpstream.ExteriorPushforwardOpenIso
import OAI.AlgebraicGeometry.SheafCohomology.AffineVanishing
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! Positive direct-image vanishing transfers through affine comparison
charts and is automatic over an open where the modification is an isomorphism. -/

namespace MumfordUpstream.AffineCoverDirectImageComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open MumfordUpstream.CartesianAffineRefinement
open MumfordUpstream.HigherDirectImageFaithfullyFlatLocal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {X S X' S' : Scheme.{0}} {π : X ⟶ S} {π' : X' ⟶ S'}
  (M : X.Modules) (N : X'.Modules) (n : ℕ)

/-- Both scheme-theoretic pullbacks in a comparison chart are taken along
the same affine base. The final field identifies the actual coefficient
modules on their common pullback. -/
structure ComparisonChart where
  T : Scheme.{0}
  Y : Scheme.{0}
  g : T ⟶ S
  g' : T ⟶ S'
  a : Y ⟶ X
  b : Y ⟶ X'
  ρ : Y ⟶ T
  affine : IsAffine T
  flat : Flat g
  flat' : Flat g'
  openMap : IsOpenMap g
  leftSquare : IsPullback a ρ π g
  rightSquare : IsPullback b ρ π' g'
  coeff : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback b).obj N

def ComparisonChart.imageOpen (c : ComparisonChart (π := π) (π' := π') M N) : S.Opens :=
  ⟨Set.range c.g, by simpa only [Set.image_univ] using c.openMap Set.univ isOpen_univ⟩

private theorem affineRefinement_of_chart [S.IsSeparated]
    (c : ComparisonChart (π := π) (π' := π') M N)
    (V : S.Opens) (hV : IsAffineOpen V) (hle : V ≤ c.imageOpen)
    (hz : ∀ ⦃T Y : Scheme.{0}⦄ [IsAffine T] (g : T ⟶ S') [Flat g]
      (a : Y ⟶ X') (ρ : Y ⟶ T), IsPullback a ρ π' g →
      schemeHZero ((Scheme.Modules.pullback a).obj N) (n+1)) :
    ∃ (T Y : Scheme.{0}) (g : T ⟶ V.toScheme) (a : Y ⟶ (π ⁻¹ᵁ V).toScheme) (ρ : Y ⟶ T),
      IsAffine T ∧ Flat g ∧ Surjective g ∧ IsPullback a ρ (π ∣_ V) g ∧
        schemeHZero ((Scheme.Modules.pullback a).obj (M.restrict (π ⁻¹ᵁ V).ι)) (n+1) := by
  let U := c.g ⁻¹ᵁ V
  let j := (c.ρ ⁻¹ᵁ U).ι
  let v := (π ⁻¹ᵁ V).ι
  let g₀ := c.g ∣_ V
  let g₁ := U.ι ≫ c.g'
  let ρ₀ := c.ρ ∣_ U
  let : IsAffine c.T := c.affine
  let : IsAffine U.toScheme := affine_preimage_of_affine_source c.g V hV
  let : Flat c.g := c.flat
  let : Flat c.g' := c.flat'
  let : Flat g₀ := inferInstanceAs (Flat (c.g ∣_ V))
  let : Flat g₁ := inferInstanceAs (Flat (U.ι ≫ c.g'))
  have hs : Surjective g₀ := surjective_morphismRestrict_of_le_range c.g V hle
  obtain ⟨a₀,h₀,ha₀⟩ := exists_restrictCartesian c.leftSquare V
  have h₁ : IsPullback (j ≫ c.b) ρ₀ π' g₁ :=
    (isPullback_morphismRestrict c.ρ U).flip.paste_horiz c.rightSquare
  let K := Scheme.Modules.pullback a₀
  let J := Scheme.Modules.pullback j
  let e : K.obj (M.restrict v) ≅ (Scheme.Modules.pullback (j ≫ c.b)).obj N :=
    K.mapIso ((Scheme.Modules.restrictFunctorIsoPullback v).app M) ≪≫
    (Scheme.Modules.pullbackComp a₀ v).app M ≪≫
    (Scheme.Modules.pullbackCongr ha₀).app M ≪≫
    (Scheme.Modules.pullbackComp j c.a).symm.app M ≪≫
    J.mapIso c.coeff ≪≫ (Scheme.Modules.pullbackComp j c.b).app N
  let F := SheafOfModules.toSheaf (c.ρ ⁻¹ᵁ U).toScheme.ringCatSheaf ⋙
    Sheaf.functorH (Opens.grothendieckTopology (c.ρ ⁻¹ᵁ U).toScheme) (n+1)
  exact ⟨U.toScheme, (c.ρ ⁻¹ᵁ U).toScheme, g₀, a₀, ρ₀, inferInstance, inferInstance, hs, h₀,
    (hz g₁ (j ≫ c.b) ρ₀ h₁).of_iso (F.mapIso e)⟩

theorem higherDirectImage_isZero_of_comparisonCover_family
    [S.IsSeparated] [X.IsSeparated] [QuasiCompact π] [M.IsQuasicoherent]
    {I : Type} (Nᵢ : I → X'.Modules)
    (c : ∀ i, ComparisonChart (π := π) (π' := π') M (Nᵢ i))
    (W : S.Opens) [IsIso (π ∣_ W)]
    (hCover : ∀ x : S, x ∈ W ∨ ∃ i, x ∈ (c i).imageOpen)
    (hz : ∀ (i : I) ⦃T Y : Scheme.{0}⦄ [IsAffine T] (g : T ⟶ S') [Flat g]
      (a : Y ⟶ X') (ρ : Y ⟶ T), IsPullback a ρ π' g →
      schemeHZero ((Scheme.Modules.pullback a).obj (Nᵢ i)) (n+1)) :
    IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat π.base).rightDerived (n+1)).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)) := by
  let W₀ : Option I → S.Opens := fun i => i.elim W (fun j => (c j).imageOpen)
  have hW : ∀ x : S, ∃ i, x ∈ W₀ i := by
    intro x
    rcases hCover x with hx | ⟨i,hi⟩
    · exact ⟨none,hx⟩
    · exact ⟨some i,hi⟩
  let B := {U : S.Opens | IsAffineOpen U ∧ ∃ i, U ≤ W₀ i}
  apply higherDirectImage_isZero_of_affineRefinements π M n B (affineBasis_subordinate W₀ hW) (fun V h => h.1)
  rintro V ⟨hV,i,hVi⟩
  cases i with
  | none =>
    let X₀ := (π ⁻¹ᵁ V).toScheme
    let : IsIso (π ∣_ V) :=
      AlgebraicExteriorModuleSheaf.morphismRestrict_isIso_of_le π (show V ≤ W from hVi)
    let : IsAffine V.toScheme := hV
    let : IsAffine X₀ := IsAffine.of_isIso (π ∣_ V)
    let M₀ := M.restrict (π ⁻¹ᵁ V).ι
    let F := SheafOfModules.toSheaf X₀.ringCatSheaf ⋙ Sheaf.functorH (Opens.grothendieckTopology X₀) (n+1)
    let e := F.mapIso ((Scheme.Modules.pullbackId X₀).app M₀)
    have hM₀ : schemeHZero M₀ (n+1) :=
      AddCommGrpCat.isZero_iff_subsingleton.mpr
        (OAI.AlgebraicGeometry.SheafCohomology.AffineVanishing.Projective.moduleAffineHSucc_subsingleton M₀ n)
    exact ⟨V.toScheme,X₀,𝟙 _,𝟙 _,π ∣_ V,inferInstance,inferInstance,inferInstance,
      IsPullback.of_id_fst, hM₀.of_iso e⟩
  | some i => exact affineRefinement_of_chart M (Nᵢ i) n (c i) V hV hVi (hz i)

theorem higherDirectImage_isZero_of_comparisonCover
    [S.IsSeparated] [X.IsSeparated] [QuasiCompact π] [M.IsQuasicoherent]
    {I : Type} (c : I → ComparisonChart (π := π) (π' := π') M N)
    (W : S.Opens) [IsIso (π ∣_ W)]
    (hCover : ∀ x : S, x ∈ W ∨ ∃ i, x ∈ (c i).imageOpen)
    (hz : ∀ ⦃T Y : Scheme.{0}⦄ [IsAffine T] (g : T ⟶ S') [Flat g]
      (a : Y ⟶ X') (ρ : Y ⟶ T), IsPullback a ρ π' g →
      schemeHZero ((Scheme.Modules.pullback a).obj N) (n+1)) :
    IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat π.base).rightDerived (n+1)).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)) :=
  higherDirectImage_isZero_of_comparisonCover_family M n (fun _ => N) c W hCover (fun _ => hz)

#print axioms higherDirectImage_isZero_of_comparisonCover_family

#print axioms higherDirectImage_isZero_of_comparisonCover

end
end MumfordUpstream.AffineCoverDirectImageComparison
