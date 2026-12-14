import CannasHarness.Chapter11HoferNativeBishopObservedHeightGapWithoutSeamChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Metric Manifold
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
  
theorem actual_bishop_same_bounded_Cayley_original_outward_height_raw
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (ε : ℝ) (hε : 0<ε)
    (hGap : ∀ᶠ n in atTop,
      let k := σ (L.τ n)
      ε≤F.boundaryHeight (k+S.tail)-F.height (k+S.tail) (S.center k)) :
    0<L.d ∧ ∃ η>0,∀ᶠ n in atTop,
      let k := σ (L.τ n)
      let p := nativeCayleyDiskChart r (S.scale k) (nativeCayleyRadialDir (S.center k)) (0:P)
      p∈nativeRoundBoundary r ∧
      η/(S.scale k)≤fderiv ℝ (F.height (k+S.tail)) p (r⁻¹ • p) := by
  obtain ⟨hd,η,hη,h⟩ := L.same_selected_height_gap_forces_origin_outward hr hα hX hJ₂ hJ ε hε hGap
  refine ⟨hd,η,hη,?_⟩
  filter_upwards [h] with n hn
  let k := σ (L.τ n)
  have hB := ((native_cayley_cartesian_bijective_boundary hr (S.scale_pos k)
    (nativeCayleyRadialDir (S.center k)) (native_cayley_radial_dir_unit _)).mapsTo
      (show (0:P).1=0 from rfl)).1
  exact ⟨hB,hn.2⟩

#print axioms actual_bishop_same_bounded_Cayley_original_outward_height_raw

