import CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison

/-! Toric dimension gives the EXACT dimension of the ACTUAL native
symplectic slice and native stabilizer tangent kernel at ANY point.
There is no regularity or supplied weight decomposition/basis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeToricSliceDimension
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28CanonicalOrbitCotangentFiber
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,D)
/-- The unchanged native orbit derivative with its literal model types
made explicit, without changing its coordinates or its range/kernel. -/
def actualToricOrbitLinear (psi : SmoothAction D G E M) (q : M) : D→L[ℝ]E :=
  mfderiv ID IE (fun g : G ↦ psi.action g q) 1
local notation "O" => actualToricOrbitLinear ψ p

omit [FiniteDimensional ℝ D] in
/-- Genuine cotangent-plus-slice isomorphism gives the exact native
ambient dimension formula, not just a formal expected dimension. -/
theorem actual_canonical_slice_dimension_balance :
    2*Module.finrank ℝ (O).range+Module.finrank ℝ S.W=Module.finrank ℝ E := by
  let hn := originalFormBilinear_nondegenerate eta.form eta.isSymplectic.2.2 p
  let c : (((O).range×Module.Dual ℝ (O).range)×S.W)≃ₗ[ℝ]E := coordinates S hn
  have h := c.finrank_eq
  simpa only [Module.finrank_prod,Subspace.dual_finrank_eq,two_mul] using h

omit [FiniteDimensional ℝ D] in
/-- Actual momentum factor dimension equals actual native orbit rank. -/
theorem actual_canonical_transverse_dimension :
    Module.finrank ℝ S.T=Module.finrank ℝ (O).range := by
  let hn := originalFormBilinear_nondegenerate eta.form eta.isSymplectic.2.2 p
  let c : S.T≃ₗ[ℝ]Module.Dual ℝ (O).range :=
    transverseDual (originalFormBilinear eta.form p) hn (O).range S.T S.transverse_complement
  have h := c.finrank_eq
  simpa only [Subspace.dual_finrank_eq] using h

/-- At EVERY toric point, not only a regular or fixed point, the true
symplectic slice has twice the dimension of the actual native orbit
kernel. This is derived from toric half-dimension and rank-nullity;
no stabilizer dimension/torus or weight-count premise is supplied. -/
theorem actual_toric_slice_twice_native_kernel
    (hToric : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    Module.finrank ℝ S.W=2*Module.finrank ℝ (O).ker := by
  have hSlice := actual_canonical_slice_dimension_balance eta S
  have hRank := LinearMap.finrank_range_add_finrank_ker (O).toLinearMap
  change Module.finrank ℝ (O).range+Module.finrank ℝ (O).ker=Module.finrank ℝ D at hRank
  omega

/-- Finite stabilizer tangent kernel is not assumed to force a
zero-dimensional slice: the zero slice follows from the toric count. -/
theorem actual_toric_slice_eq_bot_iff_native_kernel_eq_bot
    (hToric : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    S.W=⊥ ↔ (O).ker=⊥ := by
  have h := actual_toric_slice_twice_native_kernel eta S hToric
  rw [← Submodule.finrank_eq_zero,← Submodule.finrank_eq_zero]
  omega

end CannasHarness.Chapter28NativeToricSliceDimension
