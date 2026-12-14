import CannasHarness.Chapter26ActualCorrectedClassicalGroupWord

/-! Independent audit of the corrected compact classical group product.
The native data preserve the true carrier, its inherited product topology
and coordinatewise group operations, and its actual tangent commutators. -/
namespace CannasHarness.Smooth.Ch26LieGroupProduct.RAWCorrectedClassical

open scoped Matrix Matrix.Norms.Operator Quaternion Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem literal_product_topology (a b : NativeCompactPerfectRealGroup) :
    (a.prod b).topologyCarrier =
      @instTopologicalSpaceProd a.carrier b.carrier a.topologyCarrier b.topologyCarrier :=
  rfl

theorem literal_product_group_operations (a b : NativeCompactPerfectRealGroup)
    (x y : a.carrier × b.carrier) :
    letI : Group a.carrier := a.groupCarrier
    letI : Group b.carrier := b.groupCarrier
    letI : Group (a.carrier × b.carrier) := (a.prod b).groupCarrier
    x * y = (x.1*y.1,x.2*y.2) ∧ x⁻¹ = (x.1⁻¹,x.2⁻¹) :=
  ⟨rfl,rfl⟩

theorem literal_all_corrected_finite_actual_groups (t : CorrectedClassicalGroupWord) :
    let p := t.native
    letI := p.groupCarrier
    letI := p.topologyCarrier
    letI := p.normModel
    letI := p.spaceModel
    letI := p.topologyChart
    letI := p.atlas
    letI := p.smoothThree
    p.carrier = t.actualCarrier ∧ CompactSpace p.carrier ∧ T2Space p.carrier ∧
      FiniteDimensional ℝ p.vectorModel ∧ LieGroup p.model ∞ p.carrier ∧
      Submodule.span ℝ (Set.range fun v :
        GroupLieAlgebra p.model p.carrier × GroupLieAlgebra p.model p.carrier =>
          (⁅v.1,v.2⁆ : GroupLieAlgebra p.model p.carrier)) = ⊤ :=
  ⟨t.native_actualCarrier,t.native.compact,t.native.hausdorff,t.native.finiteModel,
    t.native.smooth,t.native.perfect⟩

theorem literal_genuine_mixed_first_ranks :
    ((CorrectedClassicalGroupWord.su 2 (by decide)).prod
      ((CorrectedClassicalGroupWord.so 3 (by decide)).prod
        (CorrectedClassicalGroupWord.sp 2 (by decide)))).native.carrier =
      (Matrix.specialUnitaryGroup (Fin 2) ℂ ×
       (Matrix.specialOrthogonalGroup (Fin 3) ℝ × unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]))) :=
  rfl

#print axioms literal_product_topology
#print axioms literal_product_group_operations
#print axioms literal_all_corrected_finite_actual_groups
#print axioms literal_genuine_mixed_first_ranks

end
end CannasHarness.Smooth.Ch26LieGroupProduct.RAWCorrectedClassical
