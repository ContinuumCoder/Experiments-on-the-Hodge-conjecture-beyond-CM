import Mathlib

/-! On a local spectrum sheafification leaves the sections on the whole
space unchanged. The closed point detects the member of a cover equal
to the whole space. -/

namespace MumfordUpstream.LocalSchemeSheafification

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private theorem id_mem_cover_of_specialPoint {X : TopCat} (x : X)
    (hx : ∀ U : Opens X, x ∈ U → U = ⊤)
    {S : Sieve (⊤ : Opens X)} (hS : S ∈ Opens.grothendieckTopology X ⊤) :
    S (𝟙 _) := by
  obtain ⟨U, f, hf, hU⟩ := hS x trivial
  have h := hx U hU
  subst U
  rwa [Subsingleton.elim f (𝟙 _)] at hf

/-- For a space with a point whose only open neighborhood is the whole
space, the actual sheafification map is bijective at the top open. -/
theorem sheafify_app_top_isIso_of_specialPoint {X : TopCat.{0}} (x : X)
    (hx : ∀ U : Opens X, x ∈ U → U = ⊤)
    (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℂ) :
    IsIso ((toSheafify (Opens.grothendieckTopology X) F).app (op ⊤)) := by
  let J := Opens.grothendieckTopology X
  let f := toSheafify J F
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro a b hab
    have h := id_mem_cover_of_specialPoint x hx (Presheaf.equalizerSieve_mem J f a b hab)
    change F.map (𝟙 (op (⊤ : Opens X))) a = F.map (𝟙 (op (⊤ : Opens X))) b at h
    have ha : F.map (𝟙 (op (⊤ : Opens X))) a = a :=
      ConcreteCategory.congr_hom (F.map_id (op (⊤ : Opens X))) a
    have hb : F.map (𝟙 (op (⊤ : Opens X))) b = b :=
      ConcreteCategory.congr_hom (F.map_id (op (⊤ : Opens X))) b
    exact ha.symm.trans (h.trans hb)
  · intro s
    obtain ⟨a, ha⟩ := id_mem_cover_of_specialPoint x hx (Presheaf.imageSieve_mem J f s)
    change f.app (op ⊤) a = (sheafify J F).map (𝟙 (op (⊤ : Opens X))) s at ha
    have hs : (sheafify J F).map (𝟙 (op (⊤ : Opens X))) s = s :=
      ConcreteCategory.congr_hom ((sheafify J F).map_id (op (⊤ : Opens X))) s
    exact ⟨a, ha.trans hs⟩

/-- This comparison is canonical for every local spectrum, including
prime localizations and the fraction field. -/
theorem localSpec_sheafify_app_top_isIso (B : Type) [CommRing B] [IsLocalRing B]
    (F : ((Spec (.of B)).Opens)ᵒᵖ ⥤ ModuleCat.{0} ℂ) :
    IsIso ((toSheafify (Opens.grothendieckTopology (Spec (.of B))) F).app (op ⊤)) :=
  sheafify_app_top_isIso_of_specialPoint (IsLocalRing.closedPoint B)
    (fun U hU => (IsLocalRing.closedPoint_mem_iff U).mp hU) F

#print axioms localSpec_sheafify_app_top_isIso

end
end MumfordUpstream.LocalSchemeSheafification
