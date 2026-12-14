import CannasHarness.Chapter11HoferNativeBishopSameOriginalStrictLeftActualEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
noncomputable section
open Set Filter Metric Manifold MeasureTheory Topology
open scoped ContDiff Manifold ENNReal Topology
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
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}

theorem actual_same_bounded_cayley_original_positive_finite_energy_raw
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE 𝓘(ℝ,V) ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Function.Injective (mfderiv IE 𝓘(ℝ,V) j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {Q : Set P} (hQ : IsOpen Q) (hι : ContMDiffOn IP IE ∞ ι Q) (hK : IsCompact K) (hKQ : K⊆Q)
    (hd : 0<L.d) :
    let b := fun z=>(L.g z).1
    let H := ⨆ c : AdmissibleHoferCutoff,
      ∫⁻ z in {x : P|x.1<0},ENNReal.ofReal (Form.eval₂
        (Form.exteriorDerivative (actualCutoffPullback α L.v b c.toFun)) z domainS domainT) ∂volume
    let E := fun n=>ENNReal.ofReal (nativeDiskSignedBoundaryAction α
      (F.projection (σ (L.τ n)+S.tail)) r)
    0<H ∧ H≤liminf E atTop ∧ liminf E atTop≤ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K) ∧
      H<(∞:ℝ≥0∞) := by
  obtain ⟨hE,hCap,hFinite⟩ := L.actual_bounded_Cayley_same_true_original_strict_left_energy
    hr hj hEmb hInj hα hX hJ hJJ hJs hPos hQ hι hK hKQ
  exact ⟨L.actual_bounded_Cayley_same_positive_depth_true_energy_positive
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd,hE,hCap,(hE.trans hCap).trans_lt hFinite⟩

#print axioms actual_same_bounded_cayley_original_positive_finite_energy_raw

