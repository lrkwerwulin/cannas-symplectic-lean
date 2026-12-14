import CannasHarness.Chapter11HoferNativeBishopSameHalfCayleySmoothSigned

/-! Undo the true positive linear source scale on its actual open
left domain. This is exactly the previously fixed original Cayley
limit and its native cylindrical equation, not another limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {a₀ : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_bounded_Cayley_same_original_strict_left_native_smooth_signed
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target) :
    let b := fun z=>(L.g z).1
    ContDiffOn ℝ ∞ L.g nativeHoferCROpenLeft ∧
    ContMDiffOn IP IC ∞ (fun z=>(b z,L.v z)) nativeHoferCROpenLeft ∧
    ∀ z∈nativeHoferCROpenLeft,CylindricalCRAt α X (J (L.v z)) L.v b z := by
  let U := nativeHoferCROpenLeft
  let u := fun z=>L.v (nativeBishopCayleyHalfScale z)
  let g := L.clampedHalfObservation
  let a := fun z=>(g z).1
  let b := fun z=>(L.g z).1
  let t := fun z=>(a z,u z)
  let s := nativeBishopCayleyDoubleScale
  let T := nativeBubbleAffine (0:P) 2
  have hSa (z : P) : s z=T z := by simp [s,nativeBishopCayleyDoubleScale,T,nativeBubbleAffine]
  have hMaps (z : P) (hz : z∈U) : s z∈U := native_bishop_cayley_double_scale_open_left hz
  have hU : IsOpen U := native_hofer_CR_open_left_isOpen
  obtain ⟨hGs,hTs,hCR⟩ := L.actual_bounded_Cayley_same_half_native_smooth_signed
    hr hj hEmb hInj hα hX hJ hJJ hJs
  have hgEq (z : P) (hz : z∈U) : g (s z)=L.g z := by
    have hsz := (show (s z).1<0 from hMaps z hz).le
    change L.clampedHalfObservation (s z)=L.g z
    rw [L.half_observation_eq_g_on_true_left hsz]
    exact congrArg L.g (native_bishop_cayley_half_scale_twice z)
  have huEq (z : P) : u (s z)=L.v z :=
    congrArg L.v (native_bishop_cayley_half_scale_twice z)
  have hN (z : P) (hz : z∈U) :
      (fun q=>(b q,L.v q))=ᶠ[𝓝 z] t∘s := by
    filter_upwards [hU.mem_nhds hz] with q hq
    change (b q,L.v q)=(a (s q),u (s q))
    apply Prod.ext
    · exact congrArg (fun w : ℝ×V=>w.1) (hgEq q hq).symm
    · exact (huEq q).symm
  have hs : ContMDiff IP IP ∞ s := s.contDiff.contMDiff
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have hGat : ContDiffAt ℝ ∞ g (s z) :=
      (hGs _ (hMaps z hz)).contDiffAt (hU.mem_nhds (hMaps z hz))
    have he : L.g=ᶠ[𝓝 z] g∘s := by
      filter_upwards [hU.mem_nhds hz] with q hq
      exact (hgEq q hq).symm
    exact ((hGat.comp z s.contDiff.contDiffAt).congr_of_eventuallyEq he).contDiffWithinAt
  · intro z hz
    have ht : ContMDiffAt IP IC ∞ t (s z) :=
      (hTs _ (hMaps z hz)).contMDiffAt (hU.mem_nhds (hMaps z hz))
    exact ((ht.comp z hs.contMDiffAt).congr_of_eventuallyEq (hN z hz)).contMDiffWithinAt
  · intro z hz
    have hu : ContMDiffOn IP IE ∞ u U := contMDiff_snd.comp_contMDiffOn hTs
    have ha : ContDiffOn ℝ ∞ a U := contDiff_fst.comp_contDiffOn hGs
    have hTz : T z∈U := hSa z ▸ hMaps z hz
    have hn := native_bubble_actual_CR_invariance α X J u a hU hu ha 0 2 0 z hTz (hCR _ hTz)
    have heV : nativeBubbleProjection u 0 2=L.v := by
      funext q
      change u (T q)=L.v q
      rw [←hSa]
      exact huEq q
    have heA : nativeBubbleHeight a 0 2 0=ᶠ[𝓝 z] b := by
      filter_upwards [hU.mem_nhds hz] with q hq
      change (g (T q)).1-0=(L.g q).1
      rw [←hSa,sub_zero,hgEq _ hq]
    rw [heV] at hn
    constructor
    · simpa only [heA.fderiv_eq] using hn.real_s
    · simpa only [heA.fderiv_eq] using hn.real_t
    · exact hn.horizontal_t

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_bounded_Cayley_same_original_strict_left_native_smooth_signed
end CannasHarness.Smooth.Ch11HoferNativeBubble

