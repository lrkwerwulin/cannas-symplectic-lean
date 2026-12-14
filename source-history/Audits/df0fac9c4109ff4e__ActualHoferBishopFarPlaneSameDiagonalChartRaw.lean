import CannasHarness.Chapter11HoferNativeBishopSameAffineChartWindow
import CannasHarness.Chapter11HoferNativeBishopFarAffineOriginalEnergy

/-! The actual original rows and normalized maps are unfolded in
the check. The same true extracted sequence is used in every
target chart and retains the old cutoff-energy identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology ENNReal
namespace ActualHoferBishopFarPlaneSameDiagonalChartRaw
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy CannasHarness.Smooth.Ch11HoferNativeDisk
open CannasHarness.Smooth.Ch11HoferCharacteristicDisk CannasHarness.Smooth.Ch11HoferNativeBoundary
open CannasHarness.Smooth.Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

/-- Literal same-domain inequalities and exact prelimit target coordinates. -/
theorem literal_far_plane_actual_original_rows_have_one_C0_and_chart_buffers
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Nontrivial E]
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (hFar : Tendsto (fun n=>nativeCayleyCenterDepth r (S.scale (σ n)) (S.center (σ n))) atTop atTop) :
    ∃ (τ : ℕ→ℕ) (g : P→ℝ×V),StrictMono τ ∧ StrictMono (fun n=>σ (τ n)+S.tail) ∧
      (∀ q,(g q).2∈range j) ∧
      let b := fun n=>S.center (σ (τ n))
      let ρ := fun n=>S.scale (σ (τ n))
      let k := fun n=>σ (τ n)+S.tail
      let y := fun n (q : P)=>b n+ρ n • q
      let a := fun n q=>F.height (k n) (y n q)-F.height (k n) (b n)
      let u := fun n q=>F.projection (k n) (y n q)
      TendstoLocallyUniformly (fun n q=>(a n q,j (u n q))) g atTop ∧
      ∀ x : P,∃ (Q : OpenPartialHomeomorph (ℝ×M) (ℝ×E)) (d c : ℝ),0<d ∧ 0<c ∧
        closedBall (0:ℝ×E) c⊆Q.target ∧
        ∀ᶠ n in atTop,∀ q∈closedBall x d,
          (y n q).1^2+(y n q).2^2<r^2 ∧ (a n q,u n q)∈Q.source ∧
          Q (a n q,u n q)∈closedBall 0 (c/2) := by
  obtain ⟨τ,g,hτ,hRows,_,hRan,_,hLoc,hW⟩ :=
    actual_native_bishop_global_C0_same_original_rows_chart_at_every_point F hr j hj hEmb hInj S σ hσ hFar
  refine ⟨τ,g,hτ,hRows,hRan,hLoc,fun x=>?_⟩
  obtain ⟨W⟩ := hW x
  exact ⟨W.chart,W.radius,W.buffer,W.radius_pos,W.buffer_pos,W.target_buffer,
    W.same_true_windows.mono (fun _ hn q hq=>⟨hn.1 hq,hn.2 q hq⟩)⟩

/-- Exact shifted original signed energies on every original row of
the one extracted full-plane C0 sequence, not an energy limit. -/
theorem literal_whole_plane_C0_diagonal_preserves_original_row_signed_energy
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (hFar : Tendsto (fun n=>nativeCayleyCenterDepth r (S.scale (σ n)) (S.center (σ n))) atTop atTop)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀) :
    ∃ (τ : ℕ→ℕ) (g : P→ℝ×V),StrictMono (fun n=>σ (τ n)+S.tail) ∧
      let y := fun n (q : P)=>S.center (σ (τ n))+S.scale (σ (τ n)) • q
      let k := fun n=>σ (τ n)+S.tail
      let a := fun n q=>F.height (k n) (y n q)-F.height (k n) (S.center (σ (τ n)))
      let u := fun n q=>F.projection (k n) (y n q)
      TendstoLocallyUniformly (fun n q=>(a n q,j (u n q))) g atTop ∧
        ∀ n,actualOpenDomainHoferEnergy α (u n) (a n) {q : P | (y n q).1^2+(y n q).2^2<r^2}=
          ENNReal.ofReal (nativeDiskSignedBoundaryAction α (F.projection (k n)) r) := by
  obtain ⟨τ,g,_,hRows,_,_,_,_,_,hLoc⟩ :=
    actual_native_bishop_far_affine_same_strict_rows_whole_plane_C0 F hr j hj S σ hσ hFar
  refine ⟨τ,g,hRows,hLoc,fun n=>?_⟩
  exact (actual_native_bishop_unweighted_affine_keeps_original_CR_and_energy
    F hr S (σ (τ n)) hα hX hJ hV hι hK hKV).2.2.2.2.1

#print axioms literal_far_plane_actual_original_rows_have_one_C0_and_chart_buffers
#print axioms literal_whole_plane_C0_diagonal_preserves_original_row_signed_energy
end ActualHoferBishopFarPlaneSameDiagonalChartRaw
