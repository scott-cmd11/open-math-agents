import OMAStatements.S_mo_45578
import Mathlib

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_45578.main := by
  intro X Y f _ _
  have hcl : IsClosedMap f := f.isClosedMap
  have hinj : Function.Injective f := f.injective
  have hind : Topology.IsInducing f :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap f.continuous hinj hcl).isInducing
  have haff : IsAffineHom f := isAffineHom_of_isInducing f hind hcl.isClosed_range
  have hfin : IsFinite f := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, haff⟩
  exact (IsClosedImmersion.iff_isFinite_and_mono f).mpr ⟨hfin, inferInstance⟩
