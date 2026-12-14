import CannasHarness.Chapter11HoferNativeBishopActualBoundedDepthCayleyLimit
import CannasHarness.Chapter11HoferNativeBishopCayleyCompactSeedExtraction

/-! Actual filling parameters at a fixed seam of the existing closed-left
Cayley diagonal. Compactness and injectivity identify the limit without
a new extraction. The conclusion is about values, not seam jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_same_selected_fixed_seam_filling_parameter_tendsto
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ) (hr : 0<r)
    (hK : IsCompact K) (hι : ContinuousOn ι K) (hEmb : InjOn ι K) (z : P) (hz : z.1=0) :
    let k := fun n=>σ (L.τ n)
    let G := F.reindex (fun n=>k n+S.tail)
    let f := nativeHoferBishopCayleyFillingSeed G (S.center∘k) (S.scale∘k) z
    (∀ n,f n∈K) ∧
      ∃ c∈K,ι c=L.v z ∧ (∀ c'∈K,ι c'=L.v z→c'=c) ∧
        Tendsto f atTop (𝓝[K] c) := by
  let k := fun n=>σ (L.τ n)
  let G := F.reindex (fun n=>k n+S.tail)
  let b := S.center∘k
  let ρ := S.scale∘k
  let f := nativeHoferBishopCayleyFillingSeed G b ρ z
  have hρ : ∀ n,0<ρ n := fun n=>S.scale_pos (k n)
  have hRow (n : ℕ) : f n∈K ∧ nativeHoferBishopCayleyProjection G b ρ n z=ι (f n) := by
    have h := actual_native_bishop_Cayley_filling_seed_is_original_native_trace G hr b ρ hρ z hz A n
    exact ⟨h.1,congrArg Prod.snd h.2⟩
  obtain ⟨c,hc,hE⟩ := (L.same_seam z hz).2
  let ιK : K→M := fun p=>ι p.1
  let fK : ℕ→K := fun n=>⟨f n,(hRow n).1⟩
  let cK : K := ⟨c,hc⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hC : Continuous ιK := continuousOn_iff_continuous_restrict.mp hι
  have hI : Injective ιK := fun x y h=>Subtype.ext (hEmb x.2 y.2 h)
  have hProj : Tendsto (fun n=>nativeHoferBishopCayleyProjection G b ρ n z) atTop (𝓝 (ι c)) := by
    rw [hE]
    exact L.native_projection_tend z (show z.1≤0 from hz.le)
  have hKLim : Tendsto fK atTop (𝓝 cK) :=
    (hC.isClosedEmbedding hI).tendsto_nhds_iff.mpr
      (hProj.congr fun n=>(hRow n).2)
  refine ⟨fun n=>(hRow n).1,c,hc,hE,?_,?_⟩
  · intro c' hc' he'
    exact hEmb hc' hc (he'.trans hE.symm)
  · exact tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_subtype_val.tendsto cK).comp hKLim,Eventually.of_forall fun n=>(hRow n).1⟩

end NativeBishopActualBoundedDepthCayleyC0
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_same_selected_fixed_seam_filling_parameter_tendsto
end CannasHarness.Smooth.Ch11HoferNativeBubble
