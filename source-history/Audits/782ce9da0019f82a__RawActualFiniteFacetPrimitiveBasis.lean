import CannasHarness.Chapter29FiniteFacetPrimitiveBasis

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Module
namespace RawActualFiniteFacetPrimitiveBasis
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29FiniteFacetPrimitiveBasis

private def castInt : ℤ→ₗ[ℤ]ℝ := LinearMap.toSpanSingleton ℤ ℝ 1

private theorem castInt_apply (z:ℤ) : castInt z=(z:ℝ) := by
  change z•(1:ℝ)=(z:ℝ)
  rw [←Int.cast_smul_eq_zsmul ℝ,smul_eq_mul,mul_one]

private def lowerBasis (I:Type) [Unique I] : Basis I ℤ ℤ :=
  (Basis.singleton I ℤ).map (LinearEquiv.neg ℤ)
private def lowerReal (I:Type) [Unique I] : Basis I ℝ ℝ :=
  (Basis.singleton I ℝ).map (LinearEquiv.neg ℝ)

private theorem lowerBasis_read {I:Type} [Unique I] (i:I) : lowerBasis I i=(-1:ℤ) := by
  simp [lowerBasis,Basis.map_apply]
private theorem lowerReal_read {I:Type} [Unique I] (i:I) : lowerReal I i=(-1:ℝ) := by
  simp [lowerReal,Basis.map_apply]

theorem raw_negative_integer_coordinate_not_absolute (z:ℤ) :
    (lowerReal Unit).coord () (castInt z)=((lowerBasis Unit).repr z ():ℝ) :=
  actualIntegralBasis_realCoordinate castInt (lowerBasis Unit) (lowerReal Unit) (fun i↦by
    rw [lowerBasis_read,lowerReal_read,castInt_apply,Int.cast_neg,Int.cast_one]) z ()

private def normalB (b:Bool) : ℝ := if b then -1 else 1
private def boundB (b:Bool) : ℝ := if b then 0 else 1
private def normalC (b:Bool) : ℝ := if b then 1 else -1
private def boundC (b:Bool) : ℝ := if b then 1 else 0

private theorem same_actual_interval :
    finiteHalfspacePolytope normalB boundB Finset.univ=
      finiteHalfspacePolytope normalC boundC Finset.univ := by
  ext y
  constructor
  · intro hy i _
    cases i
    · exact hy true (Finset.mem_univ _)
    · exact hy false (Finset.mem_univ _)
  · intro hy i _
    cases i
    · exact hy true (Finset.mem_univ _)
    · exact hy false (Finset.mem_univ _)

/-- The genuine lower vertex in two opposite row orderings gives
the exact same negative primitive, across different index types. -/
theorem raw_actual_interval_primitive_match :
    ∃ e:Fin 1≃Unit,∀ j,lowerBasis (Fin 1) j=lowerBasis Unit (e j) := by
  have hx : (0 : ℝ→L[ℝ]ℝ)∈finiteHalfspacePolytope normalB boundB Finset.univ := by
    intro i _
    cases i <;> norm_num [normalB,boundB]
  refine actualFiniteFacetPrimitiveBases_match castInt (lowerBasis Unit) (lowerBasis (Fin 1))
    (lowerReal Unit) (lowerReal (Fin 1)) ?_ ?_ normalB boundB Finset.univ normalC boundC Finset.univ
    (fun _↦true) (fun _↦false) (fun _↦Finset.mem_univ _) (fun _↦Finset.mem_univ _)
    ?_ ?_ 0 hx same_actual_interval (fun _↦rfl) (fun _↦rfl) ?_ ?_
  · intro i; rw [lowerBasis_read,lowerReal_read,castInt_apply,Int.cast_neg,Int.cast_one]
  · intro j; rw [lowerBasis_read,lowerReal_read,castInt_apply,Int.cast_neg,Int.cast_one]
  · exact lowerReal_read
  · exact lowerReal_read
  · intro i _ h
    cases i
    · change (0:ℝ)=1 at h
      exact (zero_ne_one h).elim
    · exact ⟨(),rfl⟩
  · intro i _ h
    cases i
    · exact ⟨0,rfl⟩
    · change (0:ℝ)=1 at h
      exact (zero_ne_one h).elim

end RawActualFiniteFacetPrimitiveBasis

#print axioms CannasHarness.Chapter29FiniteFacetPrimitiveBasis.actualIntegralBasis_realCoordinate
#print axioms CannasHarness.Chapter29FiniteFacetPrimitiveBasis.actualSupportedIntegralBases_match
#print axioms CannasHarness.Chapter29FiniteFacetPrimitiveBasis.actualFiniteFacetPrimitiveBases_match
#print axioms RawActualFiniteFacetPrimitiveBasis.raw_negative_integer_coordinate_not_absolute
#print axioms RawActualFiniteFacetPrimitiveBasis.raw_actual_interval_primitive_match
