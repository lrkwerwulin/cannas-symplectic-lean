import CannasHarness.Chapter11HoferNativeBishopFarAffineFixedDiskC0
import CannasHarness.Chapter11HoferNativeBishopFarAffineOriginalEnergy

/-! Independent literal entry points. The inputs are the original
row, center and scale, and the output is not a selected seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 700000
noncomputable section
open Set Filter Metric Function Manifold Bundle
open scoped ContDiff Manifold ENNReal Topology
namespace ActualHoferBishopFarAffineObservedInteriorRaw
open CannasHarness.Smooth.Ch11HoferEnergy CannasHarness.Smooth.Ch11HoferNativeDisk
open CannasHarness.Smooth.Ch11HoferCharacteristicDisk CannasHarness.Smooth.Ch11HoferNativeBoundary
open CannasHarness.Smooth.Ch11HoferNativeBubble
open CannasHarness.Smooth
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem literal_original_curve_has_nonzero_selected_observed_derivative
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (k : ℕ) :
    let c := S.center k
    let ρ := S.scale k
    let row := k+S.tail
    let w := fun q : P=> (F.height row (c+ρ • q)-F.height row c,j (F.projection row (c+ρ • q)))
    (1:ℝ)/2≤‖fderiv ℝ w ((0,0):P)‖ ∧
      ∀ q : P,(c+ρ • q).1^2+(c+ρ • q).2^2<r^2→‖fderiv ℝ w q‖≤4 := by
  have h := actual_native_bishop_same_far_affine_observed_estimate F j hj S k
  exact ⟨h.2.1,fun q hq=>(h.2.2 q hq).2⟩

theorem literal_original_affine_far_selected_rows_have_actual_C0_subsequence
    [CompactSpace M]
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (hFar : Tendsto (fun n=>nativeCayleyCenterDepth r (S.scale (σ n)) (S.center (σ n))) atTop atTop)
    (L : ℝ) (hL : 0≤L) :
    let B := Metric.closedBall ((0,0):P) L
    ∃ (τ : ℕ→ℕ) (g : C(↥B,ℝ×V)), StrictMono τ ∧ StrictMono (fun n=>σ (τ n)+S.tail) ∧
      (g ⟨0,mem_closedBall_self hL⟩).1=0 ∧ (∀ x,(g x).2∈range j) ∧
      TendstoUniformly (fun n (q : ↥B)=>
        let l := σ (τ n)
        let y := S.center l+S.scale l • q.1
        (F.height (l+S.tail) y-F.height (l+S.tail) (S.center l),j (F.projection (l+S.tail) y))) g atTop := by
  obtain ⟨τ,g,hτ,hk,_,_,_,h₀,hK,hLim⟩ :=
    actual_native_bishop_far_affine_subsequence_fixed_ball_C0 F hr j hj S σ hσ hFar L hL
  exact ⟨τ,g,hτ,hk,h₀,fun x=>(hK x).2,hLim⟩

theorem literal_unweighted_selected_signed_action_is_shifted_affine_hofer_energy
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    {g : ℕ→P→ℝ} (S : NativeHoferUnweightedDiskSelection r g) (l : ℕ)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀) :
    let y := fun q : P=>S.center l+S.scale l • q
    let U := {q : P | (y q).1^2+(y q).2^2<r^2}
    let a := fun q=>F.height (l+S.tail) (y q)-F.height (l+S.tail) (S.center l)
    let u := fun q=>F.projection (l+S.tail) (y q)
    actualOpenDomainHoferEnergy α u a U=
      ENNReal.ofReal (nativeDiskSignedBoundaryAction α (F.projection (l+S.tail)) r) ∧
      actualOpenDomainHoferEnergy α u a U<(∞:ℝ≥0∞) := by
  have h := actual_native_bishop_unweighted_affine_keeps_original_CR_and_energy
    F hr S l hα hX hJ hV hι hK hKV
  exact ⟨h.2.2.2.2.1,h.2.2.2.2.2.2⟩

#print axioms literal_original_curve_has_nonzero_selected_observed_derivative
#print axioms literal_original_affine_far_selected_rows_have_actual_C0_subsequence
#print axioms literal_unweighted_selected_signed_action_is_shifted_affine_hofer_energy
end ActualHoferBishopFarAffineObservedInteriorRaw
