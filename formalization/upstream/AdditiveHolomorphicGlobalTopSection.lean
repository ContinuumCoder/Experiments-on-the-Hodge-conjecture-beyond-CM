import MumfordUpstream.AdditiveHolomorphicOrdinaryCochain

/-! The actual top section of the additive global holomorphic cochain. -/

namespace MumfordUpstream.AdditiveHolomorphicBettiReadout

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.CanonicalHolomorphicBettiRealization
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4700000
set_option maxRecDepth 10000

private abbrev C := ModuleCat.{0} ℂ
private abbrev A := AddCommGrpCat.{0}
private abbrev UC : C ⥤ A := forget₂ _ _
private abbrev S (T : TopCat.{0}) := TopCat.Sheaf C T
private abbrev S₀ (T : TopCat.{0}) := Sheaf (Opens.grothendieckTopology T) A
private abbrev Γ (T : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology T) C
private abbrev Γ₀ (T : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology T) A
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev σ (T : TopCat.{0}) := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology T) C isTerminalTop
private abbrev σ₀ (T : TopCat.{0}) := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology T) A isTerminalTop

local instance topSectionComplexSheafDerived (T : TopCat.{0}) : HasDerivedCategory.{1} (S T) := HasDerivedCategory.standard _
local instance topSectionAdditiveSheafDerived (T : TopCat.{0}) : HasDerivedCategory.{1} (S₀ T) := HasDerivedCategory.standard _
local instance topSectionComplexDerived : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance topSectionAdditiveDerived : HasDerivedCategory.{1} A := HasDerivedCategory.standard _
local instance topSectionComplexGlobalAdditive (T : TopCat.{0}) : (Γ T).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) C).right_adjoint_additive
local instance topSectionAdditiveGlobalAdditive (T : TopCat.{0}) : (Γ₀ T).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) A).right_adjoint_additive

variable (T : TopCat.{0}) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]
  [FiniteDimensional ℝ F] [MetrizableSpace T] [StronglyLocallyContractibleSpace T]

private abbrev U := complexSheafUnderlying T
private abbrev K := Holomorphic.SheafComplex.sheafComplex F T
private abbrev G := Holomorphic.DeRhamComplex.complex F T
private abbrev L := holomorphicPlus T F
private abbrev h (n : ℕ) : E.f n = (n : ℤ) := by simp [E]
private abbrev e (n : ℕ) := (K T F).extendXIso E (h n)
private abbrev t (n : ℕ) := (G T F).extendXIso E (h n)

private theorem forgetSectionsIso_top (B : S T) :
    (forgetSectionsIso T).hom.app B ≫ (σ₀ T).hom.app ((U T).obj B) =
      UC.map ((σ T).hom.app B) := by
  change (UC.map ((σ T).hom.app B) ≫ 𝟙 _ ≫ (σ₀ T).inv.app ((U T).obj B)) ≫
    (σ₀ T).hom.app ((U T).obj B) = _
  simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_app]
  exact Category.comp_id _

/-- When evaluated on the top open, the global additive cochain is the
original holomorphic section followed by the sheafification unit. -/
theorem holomorphicGlobalAdditiveCochainSections_top (n : ℕ) (a : (G T F).X n) :
    ((σ₀ T).hom.app ((U T).obj ((K T F).X n)))
      ((Γ₀ T).map ((U T).map (e T F n).hom)
        ((holomorphicGlobalAdditiveCochainSections T F).f (n : ℤ) ((t T F n).inv a))) =
    (holomorphicSheafSections T F).f n a := by
  let s := holomorphicSheafSections T F
  let v := ΓCochainTopIso T (K T F)
  let v₀ := complexUnderlyingGlobalCochainsIso T (L T F)
  let B := ((K T F).extend E).X (n : ℤ)
  let k := (e T F n).hom
  let g := (forgetSectionsIso T).hom
  have hv : (v₀.hom.hom.f (n : ℤ)) = g.app B :=
    Mumford.DeligneIntersectionComplex.mapCochainComplexPlusCompNatIso_hom_f _ _ _ _ _
  have hn : g.app B ≫ (Γ₀ T).map ((U T).map k) = UC.map ((Γ T).map k) ≫ g.app ((K T F).X n) :=
    (g.naturality k).symm
  have hσ : (v.hom.f (n : ℤ)) ≫
        ((((sheafSections (Opens.grothendieckTopology T) C).obj (op ⊤)).mapHomologicalComplex (.up ℕ)).obj
          (K T F) |>.extendXIso E (h n)).hom =
      (Γ T).map k ≫ (σ T).hom.app ((K T F).X n) := ΓCochainTopIso_hom_f T (K T F) n
  have hv' : v.inv.f (n : ℤ) ≫ (Γ T).map k ≫ (σ T).hom.app ((K T F).X n) =
      ((((sheafSections (Opens.grothendieckTopology T) C).obj (op ⊤)).mapHomologicalComplex (.up ℕ)).obj
        (K T F) |>.extendXIso E (h n)).hom := by
    have hh := congrArg (fun m => m.f (n : ℤ)) v.inv_hom_id
    change v.inv.f (n : ℤ) ≫ v.hom.f (n : ℤ) = 𝟙 _ at hh
    rw [← hσ, ← Category.assoc, hh, Category.id_comp]
  have hf : (holomorphicGlobalAdditiveCochainSections T F).f (n : ℤ) =
      UC.map ((extendMap s E ≫ v.inv).f (n : ℤ)) ≫ v₀.hom.hom.f (n : ℤ) := rfl
  let readout := (σ₀ T).hom.app ((U T).obj ((K T F).X n))
  let restriction := (Γ₀ T).map ((U T).map k)
  have hForget : v₀.hom.hom.f (n : ℤ) ≫ restriction ≫ readout =
      UC.map ((Γ T).map k ≫ (σ T).hom.app ((K T F).X n)) := calc
    _ = (g.app B ≫ restriction) ≫ readout := by rw [hv,Category.assoc]
    _ = (UC.map ((Γ T).map k) ≫ g.app ((K T F).X n)) ≫ readout := congrArg (· ≫ readout) hn
    _ = _ := by rw [Category.assoc,forgetSectionsIso_top,← UC.map_comp]
  have hComplex : (extendMap s E ≫ v.inv).f (n : ℤ) ≫ (Γ T).map k ≫
      (σ T).hom.app ((K T F).X n) = (t T F n).hom ≫ s.f n := by
    let w := ((((sheafSections (Opens.grothendieckTopology T) C).obj (op ⊤)).mapHomologicalComplex (.up ℕ)).obj
      (K T F)).extendXIso E (h n)
    rw [comp_f, Category.assoc, hv', extendMap_f s E (h n)]
    change ((t T F n).hom ≫ s.f n ≫ w.inv) ≫ w.hom = _
    rw [Category.assoc,Category.assoc,w.inv_hom_id]
    exact congrArg ((t T F n).hom ≫ ·) (Category.comp_id (s.f n))
  have hc : (holomorphicGlobalAdditiveCochainSections T F).f (n : ℤ) ≫
      restriction ≫ readout =
      UC.map ((t T F n).hom ≫ s.f n) := by
    rw [hf,Category.assoc,hForget,← UC.map_comp]
    exact congrArg UC.map hComplex
  have he := ConcreteCategory.congr_hom hc (show ((UC.mapHomologicalComplex (.up ℤ)).obj
    ((G T F).extend E)).X (n : ℤ) from (t T F n).inv a)
  rw [Functor.map_comp] at he
  change readout (restriction ((holomorphicGlobalAdditiveCochainSections T F).f (n : ℤ)
    ((t T F n).inv a))) = s.f n ((t T F n).hom ((t T F n).inv a)) at he
  rwa [Iso.inv_hom_id_apply] at he

#print axioms holomorphicGlobalAdditiveCochainSections_top

end
end MumfordUpstream.AdditiveHolomorphicBettiReadout
