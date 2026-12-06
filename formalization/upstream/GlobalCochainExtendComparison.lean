import MumfordUpstream.MapExtendHomologyCompatibility
import OAI.AlgebraicGeometry.Comparison.Betti.ResolutionMapExtension

/-! Both extension conventions read the same sections of the injective
resolution in each nonnegative cochain degree. -/

namespace MumfordUpstream.GlobalCochainExtendComparison

open CategoryTheory HomologicalComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem globalCochainExtendComparison {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ)
    (e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ)) :
    Complex.Extension.mapExtendIso F e K = mapExtendCanonicalIso F K e := by
  apply Iso.ext
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : ∃ n : ℕ, e.f n = i
  · obtain ⟨n,hn⟩ := hi
    apply (cancel_mono (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso e hn).hom).mp
    rw [ResolutionMapExtension.Complex.mapExtendIso_hom_f F e K hn]
    rw [mapExtendCanonicalIso_hom_f F K e hn,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  · exact (F.map_isZero (K.isZero_extend_X e i (fun n hn => hi ⟨n,hn⟩))).eq_of_src _ _

#print axioms globalCochainExtendComparison

end
end MumfordUpstream.GlobalCochainExtendComparison
