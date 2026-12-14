import CannasHarness.Chapter11HoferNativeBishopAngleStieltjesWeakTests
import CannasHarness.Chapter11HoferNativeBishopSamePositiveDepthActualWeakBoundaryAtom

/-! Genuine weak subsequence of the true original source-circle measures,
then the verified positive-depth original atom on that very sequence.
This is concentration, not a contradiction or a curve compactness claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_source_circle_contact_measures_have_weak_subsequence
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hK : IsCompact K) (hKU : K⊆U)
    (k : ℕ→ℕ) (hk : StrictMono k) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) :
    let C := nativeFixedCharacteristicContactArea α ι K
    let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n))
    let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (k n)) (e n)
    ∃ (s : ℕ→ℕ) (D : StieltjesFunction ℝ),StrictMono s ∧ StrictMono (k∘s) ∧
      let ν := Measure.map (nativeHoferCircle r) D.measure
      IsFiniteMeasure ν ∧ ν (nativeRoundBoundary r)ᶜ=0 ∧ ν univ≤ENNReal.ofReal C ∧
      nativeHoferCircleActionWeakLimit (fun n=>μ (s n)) ν := by
  let C := nativeFixedCharacteristicContactArea α ι K
  let P₀ := fun n=>nativeHoferFixedAngleActionMeasure α (F.projection (k n)) r
  let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n))
  let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (k n)) (e n)
  let γ := nativeHoferCircle r
  obtain ⟨hC,_,hBudget⟩ := actual_native_bishop_fixed_angle_and_circle_total_common_finite_budget
    F hr hα hX hJJ hPos hU hι hK hKU
  have hEach (n : ℕ) := hBudget (k n) (b n) (ρ n) (hρ n)
  have hM (n : ℕ) : P₀ n univ≤ENNReal.ofReal C := (hEach n).2.2.2.2.2
  have hP (n : ℕ) : P₀ n (Icc (0:ℝ) 1)ᶜ=0 := (hEach n).2.1
  obtain ⟨s,D,hs,hD,hL,hR,hT,hIic,_,hLim⟩ := native_hofer_positive_angle_measure_Stieltjes_subsequence
    P₀ C hC hM hP
  let ν := Measure.map γ D.measure
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t=>
    (native_hofer_circle_velocity_hasDerivAt r t).continuousAt
  have hν : ν univ≤ENNReal.ofReal C := by
    change Measure.map γ D.measure univ≤_
    rw [Measure.map_apply hγ.measurable MeasurableSet.univ,preimage_univ,hT]
    exact ENNReal.ofReal_le_ofReal (hD 1).2
  refine ⟨s,D,hs,hk.comp hs,⟨hν.trans_lt ENNReal.ofReal_lt_top⟩,?_,hν,?_⟩
  · have h0 : γ ⁻¹' (nativeRoundBoundary r)ᶜ=(∅ : Set ℝ) := by
      ext t
      exact ⟨fun ht=>(ht (native_hofer_circle_radius_sq r t)).elim,False.elim⟩
    change Measure.map γ D.measure (nativeRoundBoundary r)ᶜ=0
    rw [Measure.map_apply hγ.measurable (native_original_round_boundary_isClosed_isCompact hr).1.measurableSet.compl,
      h0,measure_empty]
  · intro f hf hf₀ hf₁
    let g := f∘γ
    have hG : Continuous g := hf.comp hγ
    have ht := native_hofer_Stieltjes_distribution_same_sequence_weak_tests
      (fun n=>P₀ (s n)) D C hC (fun n=>hM (s n)) (fun n=>hP (s n)) hD hL hR hT hIic hLim
      g hG (fun t=>hf₀ (γ t)) (fun t=>hf₁ (γ t))
    have hMap (ξ : Measure ℝ) : (∫ t,f t ∂(Measure.map γ ξ))=∫ t,g t ∂ξ :=
      integral_map hγ.measurable.aemeasurable hf.aestronglyMeasurable
    change Tendsto (fun n=>∫ t,f t ∂(μ (s n))) atTop (𝓝 (∫ t,f t ∂ν))
    rw [hMap D.measure]
    refine ht.congr (fun n=>?_ )
    rw [show μ (s n)=Measure.map γ (P₀ (s n)) from (hEach (s n)).1,hMap]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ E] [Nontrivial E] [FiniteDimensional ℝ V]
local notation "IV" => 𝓘(ℝ,V)
variable {F : NativeFixedCharacteristicBishopFamily α X J r ι K} {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

theorem actual_same_positive_depth_original_source_circle_has_atomic_weak_subsequence
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hK : IsCompact K) (hKO : K⊆O) (hd : 0<L.d) :
    ∃ R>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W),
      ∃ ε>0,ε<R/128 ∧ ∃ η>0,
      let C := nativeFixedCharacteristicContactArea α ι K
      let m := fun n=>σ (L.τ (ψ n+n₀))
      let e := fun n=>nativeHoferOriginalCayleySeamArc r (S.scale (m n))
        (nativeCayleyRadialDir (S.center (m n)))
      let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m n+S.tail)) (e n)
      let a := fun z=>(B.originChart (g z)).1
      let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      EqOn (fun z=>B.originChart (g z)) L.trueOriginCayleyLimit
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      2*ε*η≤c₀ ∧
      ∃ (v : ℕ→ℕ) (ν : Measure P) (p : P),StrictMono v ∧
        StrictMono (fun n=>m (v n)+S.tail) ∧
        IsFiniteMeasure ν ∧ ν (nativeRoundBoundary r)ᶜ=0 ∧ ν univ≤ENNReal.ofReal C ∧
        nativeHoferCircleActionWeakLimit (fun n=>μ (v n)) ν ∧
        p∈nativeRoundBoundary r ∧
        Tendsto (fun n=>e (v n) 0) atTop (𝓝 p) ∧ ENNReal.ofReal c₀≤ν {p} ∧ 0<ν {p} := by
  obtain ⟨R,hR,n₀,ψ,g,_Dg,ε,hε,hεR,η,hη,_hG,hOrig,hSame,hLower,_,hA⟩ :=
    B.actual_same_positive_depth_weak_original_boundary_action_has_atom
      hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd
  let m := fun n=>σ (L.τ (ψ n+n₀))
  let e := fun n=>nativeHoferOriginalCayleySeamArc r (S.scale (m n))
    (nativeCayleyRadialDir (S.center (m n)))
  let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m n+S.tail)) (e n)
  obtain ⟨s,D,hs,_,hνF,hνS,hνC,hW⟩ :=
    actual_native_bishop_source_circle_contact_measures_have_weak_subsequence
      F hr hα hX hJJ (native_bishop_strict_actual_contact_positivity_nonnegative α J hStrict)
      hO hι hK hKO (fun n=>m n+S.tail) hOrig (fun n=>S.center (m n)) (fun n=>S.scale (m n))
      (fun n=>S.scale_pos (m n))
  let ν := Measure.map (nativeHoferCircle r) D.measure
  obtain ⟨p,hp,v,hv,hConv,hAt,hPos⟩ := (hA s hs ν hνF hW).2
  have hW' : nativeHoferCircleActionWeakLimit (fun n=>μ (s (v n))) ν :=
    fun f hf hf₀ hf₁=>(hW f hf hf₀ hf₁).comp hv.tendsto_atTop
  exact ⟨R,hR,n₀,ψ,g,ε,hε,hεR,η,hη,hSame,hLower,s∘v,ν,p,hs.comp hv,
    hOrig.comp (hs.comp hv),hνF,hνS,hνC,hW',hp,hConv,hAt,hPos⟩

end NativeBishopActualRegularOriginWindow
#print axioms actual_native_bishop_source_circle_contact_measures_have_weak_subsequence
#print axioms NativeBishopActualRegularOriginWindow.actual_same_positive_depth_original_source_circle_has_atomic_weak_subsequence
end CannasHarness.Smooth.Ch11HoferNativeBubble

