import MumfordUpstream.CurveHilbertDimensionBounds
import MumfordUpstream.FieldFibreSupportDimension

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry

/-- The support bound for the actual Hilbert family follows from the
residue-field dimension formula. -/
theorem classicalFlatFamilySupportDimension : ClassicalFlatFamilySupportDimension := by
  intro K _ X Y _ f g _ m n _ hf hm hFibres
  let : LocallyOfFiniteType f := hf
  exact FibreSupportDimension.supportTranscendenceDimension_le_add_of_residue_fibres
    f g m n hm (fun y => hFibres (Y.residueField y) (Y.fromSpecResidueField y))

#print axioms classicalFlatFamilySupportDimension

end MumfordUpstream.CurveProjectiveHilbertFamilies
