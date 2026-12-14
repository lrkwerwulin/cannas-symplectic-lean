import CannasHarness.Chapter11HoferNativeBishopActualBoundedDepthCayleyLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 750000
noncomputable section
open Set Filter Metric Manifold Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

/-- Literal original rows, native trace at every actual seam point,
and the same original selected centers/scales at finite depth. -/
theorem actual_original_bounded_depth_native_half_plane_raw
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (hr : 0<r) (j : M→V) (hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ j)
    (hEmb : IsEmbedding j) (A : ℝ) (hK : IsCompact K) (hι : ContinuousOn ι K)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (hNear : ¬ Tendsto (fun n=>S.scaledDistance (σ n)) atTop atTop) :
    ∃ (τ : ℕ→ℕ) (d : ℝ) (g : P→ℝ×V) (v : P→M),
      let k := fun n=>σ (τ n)
      let T := fun n=>nativeCayleyDiskChart r (S.scale (k n)) (nativeCayleyRadialDir (S.center (k n)))
      let Z := fun n=>nativeCayleyOriginalCenterPoint r (S.scale (k n)) (S.center (k n))
      StrictMono τ ∧ StrictMono (fun n=>k n+S.tail) ∧ 0≤d ∧
      Tendsto (fun n=>(r-‖Complex.equivRealProdCLM.symm (S.center (k n))‖)/S.scale (k n)) atTop (𝓝 d) ∧
      Tendsto Z atTop (𝓝 ((-d,0):P)) ∧
      (∀ n,(Z n).1<0 ∧ T n (Z n)=S.center (k n)) ∧
      LipschitzWith (8:NNReal) g ∧ Continuous v ∧ (∀ z,j (v z)=(g z).2) ∧
      (∀ L : ℝ,TendstoUniformlyOn
        (fun n z=>(F.height (k n+S.tail) (T n z)-(F.boundaryHeight (k n+S.tail)-A),
          j (F.projection (k n+S.tail) (T n z))))
        g atTop (closedBall (0:P) L∩{z : P|z.1≤0})) ∧
      (∀ z : P,z.1=0→(g z).1=A ∧ ∃ p∈K,ι p=v z) ∧
      Tendsto (fun n=>(F.height (k n+S.tail) (S.center (k n))-(F.boundaryHeight (k n+S.tail)-A),
        j (F.projection (k n+S.tail) (S.center (k n))))) atTop (𝓝 (g ((-d,0):P))) := by
  obtain ⟨L⟩ := actual_native_bishop_bounded_depth_closed_cayley_native_C0 F hr j hj hEmb A hK hι S σ hσ hNear
  exact ⟨L.τ,L.d,L.g,L.v,L.strict_refine,L.strict_actual,L.depth_nonneg,L.depth_tend,L.center_tend,
    L.selected_points_strict_and_exact,L.observed_limit_Lipschitz,L.native_limit_continuous,
    L.common_original_projection,L.value_tend,L.same_seam,L.actual_selected_values_tend⟩

#print axioms actual_original_bounded_depth_native_half_plane_raw

