import CannasHarness.Chapter28ActualBookFullGroupBasicComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualLocalNativeComparisonSmooth
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ActualPullback

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
variable {k : ℕ}

/-- The part of the given native inverse chart lying over the
actual open domain of the original partial comparison. -/
def actualNativeCoefficientDomain (U:Set M) (p:M) : Set E :=
  (chartAt E p).target∩(chartAt E p).symm⁻¹' U

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualNativeCoefficientDomain_open (U:Set M) (hU:IsOpen U) (p:M) :
    IsOpen (actualNativeCoefficientDomain (E:=E) U p) :=
  (chartAt E p).isOpen_inter_preimage_symm hU

omit [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- The true composition identity of native coefficient
pullbacks holds on precisely the available local chart window. -/
theorem actualNativeLocalPullback_inChart
    (f:M→N) (A:Form F N k) (U:Set M) (hU:IsOpen U) (hf:ContMDiffOn I₀ I₁ ∞ f U)
    (p:M) (y:E) (hy:y∈actualNativeCoefficientDomain (E:=E) U p) :
    Form.inChart (Form.pullback f A) p y=
      (Form.pullback (E:=E) (f ∘ (chartAt E p).symm) A y : E [⋀^Fin k]→L[ℝ]ℝ) := by
  let c := chartAt E p
  let q := c.symm y
  let d : E→L[ℝ]E := mfderiv I₀ I₀ c.symm y
  let a : E→L[ℝ]F := mfderiv I₀ I₁ f q
  let j : E→L[ℝ]F := mfderiv I₀ I₁ (f ∘ c.symm) y
  have hc : ContMDiffOn I₀ I₀ ∞ c.symm c.target := contMDiffOn_chart_symm
  have h₁ := (hc y hy.1).contMDiffAt (c.open_target.mem_nhds hy.1)
  have h₂ := (hf q hy.2).contMDiffAt (hU.mem_nhds hy.2)
  have hj : j=a.comp d :=
    mfderiv_comp y (h₂.mdifferentiableAt (by simp)) (h₁.mdifferentiableAt (by simp))
  apply ContinuousAlternatingMap.ext
  intro v
  change A (f q) (fun i↦a (d (v i)))=A (f q) (fun i↦j (v i))
  apply congrArg (A (f q))
  funext i
  exact (congrArg (fun L:E→L[ℝ]F↦L (v i)) hj).symm

variable [FiniteDimensional ℝ E]

/-- Actual chartwise C∞ pullback coefficients along a native
map only known to be smooth on its true open source. -/
theorem actualNativeLocalPullback_coefficients_smooth
    (f:M→N) (A:Form F N k) (hA:A.IsSmooth) (U:Set M) (hU:IsOpen U)
    (hf:ContMDiffOn I₀ I₁ ∞ f U) (p:M) :
    ContDiffOn ℝ ∞ (Form.inChart (Form.pullback f A) p)
      (actualNativeCoefficientDomain (E:=E) U p) := by
  let c := chartAt E p
  let W := actualNativeCoefficientDomain (E:=E) U p
  let g : E→N := f ∘ c.symm
  have hW : IsOpen W := actualNativeCoefficientDomain_open U hU p
  have hc : ContMDiffOn I₀ I₀ ∞ c.symm c.target := contMDiffOn_chart_symm
  have hg : ContMDiffOn I₀ I₁ ∞ g W := hf.comp (hc.mono inter_subset_left) (fun _ hy↦hy.2)
  let out : E→E [⋀^Fin k]→L[ℝ]ℝ := fun y↦Form.pullback (E:=E) g A y
  have h : ContDiffOn ℝ ∞ out W := by
    intro y hy
    have hd : ContDiffAt ℝ ∞ out y := actual_local_pullback_contDiffAt A hA g hW hg y hy
    exact hd.contDiffWithinAt
  exact h.congr
    (fun y hy↦actualNativeLocalPullback_inChart f A U hU hf p y hy)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualNativeInChart_sub (A B:Form E M k) (p:M) :
    Form.inChart (A-B) p=Form.inChart A p-Form.inChart B p := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- Smoothness of the exact comparison difference on the real
open chart domains, without extending the partial map globally. -/
theorem actualNativeComparisonDifference_coefficients_smooth
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M k) (B:Form F N k)
    (hA:A.IsSmooth) (hB:B.IsSmooth) (p:M) :
    ContDiffOn ℝ ∞ (Form.inChart (Form.pullback (C:M→N) B-A) p)
      (actualNativeCoefficientDomain (E:=E) C.source p) := by
  rw [actualNativeInChart_sub]
  exact (actualNativeLocalPullback_coefficients_smooth (C:M→N) B hB C.source
    C.open_source C.contMDiffOn_toFun p).sub ((hA p).mono inter_subset_left)

end CannasHarness.Chapter28ActualLocalNativeComparisonSmooth
