import CannasHarness.Chapter29StandardCircleProductManifold
import CannasHarness.Chapter28PivotKernelTorusHomeomorph

/-! Native smoothness of the ACTUAL signed integer monomials in stock
Circle-product coordinates, including negative powers and full inverse
reconstruction. No assumed smooth monomial/kernel embedding. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29NativePivotPhaseSmoothness
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28PivotKernelTorusHomeomorph
variable (C : Type*) [Fintype C]

theorem nativeCircleProduct_zpow_contMDiff (c : C) (a : ℤ) :
    letI := standardCircleProductChartedSpace C
    ContMDiff 𝓘(ℝ,CircleProductModel C) (𝓡 1) ∞ (fun u : C→Circle↦u c^a) := by
  letI := standardCircleProductChartedSpace C
  cases a with
  | ofNat n =>
      convert! (standardCircleProduct_eval_contMDiff C c).pow n using 1
  | negSucc n => simpa only [zpow_negSucc] using ((standardCircleProduct_eval_contMDiff C c).pow (n+1)).inv

/-- All actual finite integer monomials are natively smooth, with no
restriction to positive exponents or presumed character smoothness. -/
theorem nativeCircleProduct_monomial_contMDiff (a : C→ℤ) :
    letI := standardCircleProductChartedSpace C
    ContMDiff 𝓘(ℝ,CircleProductModel C) (𝓡 1) ∞ (fun u : C→Circle↦∏c,u c^(a c)) := by
  classical
  letI := standardCircleProductChartedSpace C
  have h : ∀s : Finset C,ContMDiff 𝓘(ℝ,CircleProductModel C) (𝓡 1) ∞
      (fun u : C→Circle↦∏c∈s,u c^(a c)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contMDiff_const (c := (1 : Circle)))
    | @insert c s hc hs =>
      convert! (nativeCircleProduct_zpow_contMDiff C c (a c)).mul hs using 1
      funext u
      exact Finset.prod_insert hc
  exact h Finset.univ

/-- Each ORIGINAL ambient phase of the explicit pivot reconstruction
is a true native smooth map to the STOCK Circle manifold. -/
theorem nativePivotTorusFill_phase_contMDiff
    {J K : Type*} (A : J→K→ℤ) (e : K⊕C≃J) (j : J) :
    letI := standardCircleProductChartedSpace C
    ContMDiff 𝓘(ℝ,CircleProductModel C) (𝓡 1) ∞ (fun u : C→Circle↦pivotTorusFill A e u j) := by
  letI := standardCircleProductChartedSpace C
  obtain ⟨k|c,rfl⟩ := e.surjective j
  · simpa only [pivotTorusFill_pivot] using
      (nativeCircleProduct_monomial_contMDiff C (fun c↦A (e (Sum.inr c)) k)).inv
  · simpa only [pivotTorusFill_free] using standardCircleProduct_eval_contMDiff C c

end CannasHarness.Chapter29NativePivotPhaseSmoothness
