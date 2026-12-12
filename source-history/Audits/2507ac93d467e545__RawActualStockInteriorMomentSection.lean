import CannasHarness.Chapter28ActualStockInteriorMomentSection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.RawActualStockInteriorMomentSection
open CannasHarness.Chapter28ActualStockInteriorMomentSection

abbrev P := (ℝ × ℝ)
def μ : P→ℝ := fun p↦p.1+2
def σ : ℝ→P := fun q↦(q-2,7)

/-- The true translated native moment derivative is onto at a
nonzero center, using a real smooth right inverse on a genuinely
restricted open interval rather than a global map identity input. -/
theorem literal_shifted_native_submersion :
    Surjective (mfderiv 𝓘(ℝ,P) 𝓘(ℝ,ℝ) μ (3,7):P→L[ℝ]ℝ) := by
  have hμ : ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,ℝ) ∞ μ := (contDiff_fst.add contDiff_const).contMDiff
  have hσ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,P) ∞ σ :=
    ((contDiff_id.sub contDiff_const).prodMk contDiff_const).contMDiff
  refine actualNativeMomentSurjective_of_localSection μ hμ (3,7) 5 (Ioo 4 6) isOpen_Ioo ?_
    σ hσ.contMDiffOn ?_ (fun q _↦?_ )
  · norm_num
  · norm_num [σ]
  · simp [μ,σ]

#print axioms literal_shifted_native_submersion
end CannasHarness.RawActualStockInteriorMomentSection
