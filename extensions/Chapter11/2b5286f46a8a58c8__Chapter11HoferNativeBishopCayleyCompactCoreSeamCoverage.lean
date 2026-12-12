import CannasHarness.Chapter11HoferNativeBishopSameCayleyLeftWindowEnergy

/-! True native chart coverage at the seam of the actual normalized
Bishop maps. An open-left target bound alone is not enough: the
original values must be in a fixed compact chart core, closed after
mapping out to the Hausdorff native target. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

private theorem native_hofer_seam_approach_in_original_left (z : P) (hz : z.1=0) :
    ∃ w : ℕ→P,Tendsto w atTop (𝓝 z) ∧ ∀ j,w j∈nativeHoferCROpenLeft := by
  let w : ℕ→P := fun j=>(z.1-1/((j:ℝ)+1),z.2)
  have hε : Tendsto (fun j : ℕ=>1/((j:ℝ)+1)) atTop (𝓝 (0:ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hX : Tendsto (fun j : ℕ=>z.1-1/((j:ℝ)+1)) atTop (𝓝 z.1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=z.1)).sub hε
  refine ⟨w,hX.prodMk_nhds (tendsto_const_nhds (x:=z.2)),?_⟩
  intro j
  change z.1-1/((j:ℝ)+1)<0
  rw [hz,zero_sub]
  exact neg_neg_of_pos (one_div_pos.mpr (by positivity))

theorem actual_native_bishop_Cayley_compact_chart_core_covers_seam
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (height : ℝ) (hρ : ∀ n,0<ρ n) (n : ℕ)
    (Q : OpenPartialHomeomorph W (ℝ×M)) {V : Set P} (hV : IsOpen V)
    {C : Set W} (hC : IsCompact C) (hCs : C⊆Q.source)
    (hLeft : let y := fun z=>(nativeHoferBishopCayleyFixedHeight F b ρ height n z,
        nativeHoferBishopCayleyProjection F b ρ n z)
      ∀ z∈V∩nativeHoferCROpenLeft,y z∈Q.target ∧ Q.symm (y z)∈C) :
    let y := fun z=>(nativeHoferBishopCayleyFixedHeight F b ρ height n z,
      nativeHoferBishopCayleyProjection F b ρ n z)
    ∀ z∈V∩nativeHoferCRClosedLeft,y z∈Q.target ∧ Q.symm (y z)∈C := by
  let y := fun z=>(nativeHoferBishopCayleyFixedHeight F b ρ height n z,
    nativeHoferBishopCayleyProjection F b ρ n z)
  have hT : IsClosed (Q '' C) := (hC.image_of_continuousOn (Q.continuousOn.mono hCs)).isClosed
  obtain ⟨hu,ha⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left F hr b ρ height hρ n
  have hy : ContinuousOn y nativeHoferCRClosedLeft := ha.continuousOn.prodMk hu.continuousOn
  dsimp only
  intro z hz
  rcases lt_or_eq_of_le (show z.1≤0 from hz.2) with h|h
  · exact hLeft z ⟨hz.1,h⟩
  obtain ⟨w,hw,hW⟩ := native_hofer_seam_approach_in_original_left z h
  have hWV : ∀ᶠ j in atTop, w j∈V := hw.eventually (hV.mem_nhds hz.1)
  have hWL : Tendsto w atTop (𝓝[nativeHoferCRClosedLeft] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw,Eventually.of_forall (fun j=>(show (w j).1<0 from hW j).le)⟩
  have hImage : ∀ᶠ j in atTop, y (w j)∈Q '' C := hWV.mono (fun j hj=>by
    have ⟨ht,hc⟩ := hLeft (w j) ⟨hj,hW j⟩
    exact ⟨Q.symm (y (w j)),hc,Q.right_inv ht⟩)
  obtain ⟨c,hc,he⟩ := hT.mem_of_tendsto ((hy z hz.2).tendsto.comp hWL) hImage
  have hcs : c∈Q.source := hCs hc
  have ht : y z∈Q.target := he ▸ Q.map_source hcs
  exact ⟨ht,(show Q.symm (y z)=c from by rw [←he,Q.left_inv hcs]) ▸ hc⟩

#print axioms actual_native_bishop_Cayley_compact_chart_core_covers_seam
end CannasHarness.Smooth.Ch11HoferNativeBoundary
