import CannasHarness.Chapter11HoferNativeBishopSameOriginalCayleySmoothSigned

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Metric Manifold Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {H : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}

theorem actual_same_bounded_cayley_original_open_left_smooth_signed_raw
    (L : NativeBishopActualBoundedDepthCayleyC0 F j H S σ)
    (hr : 0<r) (hj : ContMDiff IE 𝓘(ℝ,V) ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Function.Injective (mfderiv IE 𝓘(ℝ,V) j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target) :
    let b := fun z=>(L.g z).1
    ContDiffOn ℝ ∞ L.g {z : P|z.1<0} ∧
    ContMDiffOn IP (ModelWithCorners.prod 𝓘(ℝ,ℝ) IE) ∞ (fun z=>(b z,L.v z)) {z : P|z.1<0} ∧
    ∀ z : P,z.1<0→
      let D := mfderiv IP IE L.v z
      fderiv ℝ b z domainS=Form.eval₁ α (L.v z) (D domainT) ∧
      fderiv ℝ b z domainT= -Form.eval₁ α (L.v z) (D domainS) ∧
      reebProjection α X (L.v z) (D domainT)=J (L.v z)
        (reebProjection α X (L.v z) (D domainS)) := by
  obtain ⟨hG,hN,hC⟩ := L.actual_bounded_Cayley_same_original_strict_left_native_smooth_signed
    hr hj hEmb hInj hα hX hJ hJJ hJs
  refine ⟨hG,hN,fun z hz=>?_⟩
  exact ⟨(hC z hz).real_s,(hC z hz).real_t,(hC z hz).horizontal_t⟩

#print axioms actual_same_bounded_cayley_original_open_left_smooth_signed_raw

