import OAI.AlgebraicGeometry.Comparison.Betti.Complex.Adjunction
import OAI.AlgebraicTopology.Sheaf.OpenRestriction

/-! A cochain map into the ordinary direct image on an open factors
through any cochain map which becomes invertible on that open. -/

namespace MumfordUpstream.OpenCochainDirectImageExtension

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Sheaf.OpenRestriction

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev C := AddCommGrpCat.{0}
private abbrev Sh (X : TopCat.{0}) := TopCat.Sheaf C X
private abbrev P {X : TopCat.{0}} (W : Opens X) := TopCat.Sheaf.pushforward C W.inclusion'
private abbrev R {X : TopCat.{0}} (W : Opens X) := W.isOpenEmbedding.sheafPullback C

local instance openDirectImageZero {X : TopCat.{0}} (W : Opens X) : (P W).PreservesZeroMorphisms := ⟨by intros; rfl⟩
local instance openDirectImageAdditive {X : TopCat.{0}} (W : Opens X) : (P W).Additive :=
  ⟨by intros; rfl⟩
local instance openPullbackAdditive {X : TopCat.{0}} (W : Opens X) : (R W).Additive :=
  TopCat.openSheafRestriction_additive X W
local instance openPullbackZero {X : TopCat.{0}} (W : Opens X) : (R W).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso (W.isOpenEmbedding.sheafPullbackIso C)

def openSheafDirectAdjunction {X : TopCat.{0}} (W : Opens X) : R W ⊣ P W := by
  let S := (Opens.toTopCat X).obj W
  let f : S ⟶ X := W.inclusion'
  let h : Topology.IsOpenEmbedding f := W.isOpenEmbedding
  let : h.functor.IsContinuous (Opens.grothendieckTopology S) (Opens.grothendieckTopology X) :=
    Topology.IsOpenEmbedding.functor_isContinuous h
  let : (Opens.map f).IsContinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology S) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map f
    · exact coverPreserving_opens_map f
  exact h.isOpenMap.adjunction.sheafPushforwardContinuous
    (Opens.grothendieckTopology S) (Opens.grothendieckTopology X)

def openCochainDirectAdjunction {X : TopCat.{0}} (W : Opens X) :
    (R W).mapHomologicalComplex (.up ℤ) ⊣ (P W).mapHomologicalComplex (.up ℤ) :=
  Complex.Adjunction.onComplexes (openSheafDirectAdjunction W) (.up ℤ)

theorem openDirectImageHom_ext {X : TopCat.{0}} (W : Opens X)
    {M N : Sh X} (v : M ⟶ N) [IsIso ((R W).map v)]
    {B : Sh ((Opens.toTopCat X).obj W)} {a b : N ⟶ (P W).obj B}
    (h : v ≫ a = v ≫ b) : a = b := by
  let e := openSheafDirectAdjunction W
  apply (e.homEquiv N B).symm.injective
  apply (cancel_epi ((R W).map v)).mp
  rw [← e.homEquiv_naturality_left_symm,← e.homEquiv_naturality_left_symm,h]

variable {X : TopCat.{0}} (W : Opens X)
  {K L : CochainComplex (Sh X) ℤ} (v : K ⟶ L)
  (h : IsIso (((R W).mapHomologicalComplex (.up ℤ)).map v))
  {B : CochainComplex (Sh ((Opens.toTopCat X).obj W)) ℤ}
  (m : K ⟶ ((P W).mapHomologicalComplex (.up ℤ)).obj B)

/-- The adjoint of the extension is the original adjoint applied after
the inverse of the restricted cochain map. -/
def extendCochainToDirectImage : L ⟶ ((P W).mapHomologicalComplex (.up ℤ)).obj B :=
  letI := h
  let e := openCochainDirectAdjunction W
  (e.homEquiv L B) (inv (((R W).mapHomologicalComplex (.up ℤ)).map v) ≫ (e.homEquiv K B).symm m)

theorem comp_extendCochainToDirectImage : v ≫ extendCochainToDirectImage W v h m = m := by
  letI := h
  let e := openCochainDirectAdjunction W
  apply (e.homEquiv K B).symm.injective
  rw [e.homEquiv_naturality_left_symm]
  change ((R W).mapHomologicalComplex (.up ℤ)).map v ≫
    (e.homEquiv L B).symm ((e.homEquiv L B)
      (inv (((R W).mapHomologicalComplex (.up ℤ)).map v) ≫ (e.homEquiv K B).symm m)) = _
  rw [Equiv.symm_apply_apply,IsIso.hom_inv_id_assoc]

/-- A normalized formula for a component can be checked before taking
the inverse of the open comparison. -/
theorem extendCochainToDirectImage_f_unique (n : ℤ) (d : L.X n ⟶ (P W).obj (B.X n))
    (hd : v.f n ≫ d = m.f n) : (extendCochainToDirectImage W v h m).f n = d := by
  let a := openSheafDirectAdjunction W
  let e := (extendCochainToDirectImage W v h m).f n
  have he : v.f n ≫ e = m.f n := congrArg (fun m₀ => m₀.f n) (comp_extendCochainToDirectImage W v h m)
  have he' := he.trans hd.symm
  let : IsIso (((R W).mapHomologicalComplex (.up ℤ)).map v) := h
  let : IsIso ((R W).map (v.f n)) :=
    (HomologicalComplex.eval _ _ n).map_isIso (((R W).mapHomologicalComplex (.up ℤ)).map v)
  apply (a.homEquiv (L.X n) (B.X n)).symm.injective
  apply (cancel_epi ((R W).map (v.f n))).mp
  rw [← a.homEquiv_naturality_left_symm, ← a.homEquiv_naturality_left_symm,he']

include h in
/-- A direct-image cochain map is determined by precomposition with a
morphism which is invertible on the open. -/
theorem cochainToDirectImage_ext (a b : L ⟶ ((P W).mapHomologicalComplex (.up ℤ)).obj B)
    (hab : v ≫ a = v ≫ b) : a = b := by
  apply HomologicalComplex.Hom.ext
  funext n
  have h₁ := extendCochainToDirectImage_f_unique W v h (v ≫ a) n (a.f n) rfl
  have h₂ := extendCochainToDirectImage_f_unique W v h (v ≫ a) n (b.f n)
    (congrArg (fun (k : K ⟶ ((P W).mapHomologicalComplex (.up ℤ)).obj B) => k.f n) hab.symm)
  exact h₁.symm.trans h₂

#print axioms comp_extendCochainToDirectImage
#print axioms cochainToDirectImage_ext
#print axioms extendCochainToDirectImage_f_unique
#print axioms openDirectImageHom_ext

end
end MumfordUpstream.OpenCochainDirectImageExtension
